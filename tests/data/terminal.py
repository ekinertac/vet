# Runs a program in a pseudo terminal and tells what it did to the terminal.
#
# Used by: `tests/keys.rs` and `tests/blocks.rs`. Only the standard library of Python.
#
#   python3 terminal.py STEP.. -- COMMAND..
#
# The steps, in order: `want:TEXT` waits until the program has written the text after the one
# before, `send:TEXT` types it, `signal:NAME` sends a signal to the program, `sleep:MS` waits, and
# `keys` waits until the terminal gives single keys without an echo. `deaf:MS` waits and reads
# nothing, and `end:MS` is for a program that must end in this time although nobody reads. `\e` and `\n` in a text are as in C.
#
# Output: `code N` (below 0 for a signal), `settings same` or `settings changed`, `processor MS`
# for the whole run, `answer MS` from the last `send` to the end of the `want` after it, a line
# `output`, and then all that the program wrote.
#
# - The settings are those of the terminal before the start and after the end. macOS also sets
#   PENDIN when lines come back, until the first line is read, so that flag does not count.

import fcntl, os, pty, select, signal, struct, sys, termios, time

LIMIT = 30


def settings(fd):
    now = termios.tcgetattr(fd)
    now[3] &= ~getattr(termios, "PENDIN", 0)
    return now


def main():
    split = sys.argv.index("--")
    steps, command = sys.argv[1:split], sys.argv[split + 1:]
    master, slave = pty.openpty()
    fcntl.ioctl(slave, termios.TIOCSWINSZ, struct.pack("HHHH", 24, 80, 0, 0))
    before = settings(slave)
    fcntl.ioctl(slave, termios.TIOCSCTTY, 0)
    # Ctrl-C reaches this process too. A handler, because the program would inherit SIG_IGN.
    for number in (signal.SIGINT, signal.SIGQUIT):
        signal.signal(number, lambda *_: None)
    child = os.fork()
    if child == 0:
        for fd in (0, 1, 2):
            os.dup2(slave, fd)
        os.closerange(3, 256)
        os.execvp(command[0], command)
    output, seen, sent, answer = b"", 0, 0.0, 0.0
    ended = (0, 0, None)

    def more(wait):
        nonlocal output
        if not select.select([master], [], [], wait)[0]:
            return False
        output += os.read(master, 65536)
        return True

    def fail(why):
        os.kill(child, signal.SIGKILL)
        sys.exit("%s in:\n%r" % (why, output))

    for step in steps:
        kind, _, text = step.partition(":")
        text = text.replace("\\e", "\x1b").replace("\\n", "\n").encode()
        if kind == "want":
            end = time.time() + LIMIT
            while output.find(text, seen) < 0:
                if time.time() > end:
                    fail("no %r" % text)
                more(0.1)
            seen = output.find(text, seen) + len(text)
            answer = time.time() - sent
        elif kind == "send":
            sent = time.time()
            os.write(master, text)
        elif kind == "signal":
            os.kill(child, getattr(signal, text.decode()))
        elif kind == "sleep":
            end = time.time() + int(text) / 1000
            while time.time() < end:
                more(max(0, end - time.time()))
        elif kind == "keys":
            end = time.time() + LIMIT
            while settings(slave)[3] & (termios.ICANON | termios.ECHO):
                if time.time() > end:
                    fail("no single keys")
                more(0.01)
        elif kind == "deaf":
            time.sleep(int(text) / 1000)
        elif kind == "end":
            end = time.time() + int(text) / 1000
            while not ended[0]:
                if time.time() > end:
                    fail("no end while nobody reads")
                time.sleep(0.01)
                ended = os.wait4(child, os.WNOHANG)
    end = time.time() + LIMIT
    while not ended[0]:
        if time.time() > end:
            fail("no end")
        more(0.01)
        ended = os.wait4(child, os.WNOHANG)
    _, status, used = ended
    while more(0):
        pass
    print("code", -os.WTERMSIG(status) if os.WIFSIGNALED(status) else os.WEXITSTATUS(status))
    print("settings", "same" if settings(slave) == before else "changed")
    print("processor %.0f" % ((used.ru_utime + used.ru_stime) * 1000))
    print("answer %.1f" % (answer * 1000))
    print("output")
    sys.stdout.flush()
    sys.stdout.buffer.write(output)


# The terminal is gone as soon as the first process of its session ends, so that is this script
# and not the program. A new session needs a new process.
leader = os.fork()
if leader == 0:
    os.setsid()
    main()
else:
    sys.exit(os.waitstatus_to_exitcode(os.waitpid(leader, 0)[1]) != 0)
