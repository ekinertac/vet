#!/bin/zsh -f
# Plays the game with falling blocks: programs/blocks/play.sh [SEED]
#
# The game is in the Vet files of this folder. This script does only what a Vet program cannot:
# it waits for a key, measures the time and runs the built program once for each picture (see
# main.vet for the arguments and the output). It needs only what macOS has.
#
# - The program says how long to wait when no key comes, so nothing runs in a pause.
# - The output is complete before the first byte of it is shown, and one call writes it. So
#   there is never half a picture.
# - The loop starts no other process than the game, because each one costs a few milliseconds.
# - Each way out goes through `restore`, also Ctrl-C and an error of the game.

zmodload zsh/system || exit 1
typeset -F SECONDS

fail() {
  print -ru2 -- "$1"
  exit 1
}

here=${0:A:h}
root=${here:h:h}
# The tests set VET to the program that they test.
vet=${VET:-$root/target/release/vet}
game=${vet:h}/blocks

[[ -t 0 && -t 1 ]] || fail "play.sh: this needs a terminal"
[[ -x $vet ]] || fail "play.sh: build Vet first, with: cargo build --release"
# Some pseudo terminals say that they have 0 rows.
size=($(stty size))
(( size[1] == 0 || size[1] >= 22 && size[2] >= 41 )) || fail "play.sh: the terminal needs 22 rows and 41 columns"
"$vet" build "$here/main.vet" -o "$game" || exit 1

old=$(stty -g) || exit 1
last=
restore() {
  trap '' INT TERM HUP QUIT
  stty "$old"
  # Shows the cursor, ends a picture that was cut off and goes back to the normal screen.
  print -rn -- $'\e[?2026l\e[0m\e[?25h\e[?1049l'
  [[ -z $last ]] || print -r -- "$last"
}
trap restore EXIT
trap 'exit 130' INT
trap 'exit 131' QUIT
trap 'exit 129' HUP
trap 'exit 143' TERM

# Single keys without an echo. Ctrl-C still works. Ctrl-Z, Ctrl-Y and Ctrl-S would stop the
# game with the terminal in this mode, so they do nothing.
stty -icanon -echo -ixon min 1 time 0 susp undef dsusp undef
print -rn -- $'\e[?1049h\e[?25l\e[2J'

# Bytes and not characters: a terminal can send a part of a character.
LC_ALL=C
seed=${1:-$(( RANDOM * 32768 + RANDOM ))}
out=$("$game" new "$seed" 2>&1 </dev/null)
code=$?
drawn=$SECONDS

while (( code == 0 )); do
  wait_ms=${out%%$'\n'*}
  rest=${out#*$'\n'}
  state=${rest%%$'\n'*}
  syswrite -- "${rest#*$'\n'}" || exit 1

  # Until a key comes, or until the piece falls. `drawn` is when the last step began.
  typeset -F left=$(( drawn + wait_ms / 1000.0 - SECONDS ))
  (( left > 0 )) || left=0
  keys=
  sysread -t $left keys
  case $? in
    0|4) ;;             # keys, or no key in this time
    *) exit 1 ;;        # the terminal is gone
  esac

  # Other bytes mean nothing to the game, and an argument must be UTF-8.
  keys=${keys//[^ -~$'\e']/}
  now=$SECONDS
  # Only whole milliseconds count, and the part that is left counts in the next step.
  integer ms=$(( (now - drawn) * 1000 ))
  drawn=$(( drawn + ms / 1000.0 ))
  out=$("$game" step "$state" "$ms" "$keys" 2>&1 </dev/null)
  code=$?
done

# The last words of the game, or its error. They come after the normal screen is back.
last=$out
(( code == 3 )) || exit 1
