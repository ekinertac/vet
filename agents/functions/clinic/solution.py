"""Careful Python solution of the task `clinic`, written from task.md.

inputs.py takes the expected results from it. solution.vet is the second, separate solution.
"""

from dataclasses import dataclass
from enum import Enum


class Urgency(Enum):
    Low = 0
    Normal = 1
    High = 2
    Emergency = 3


@dataclass
class Patient:
    arrival: int
    urgency: Urgency
    treatment: int
    patience: int


def level_at(patient, minute):
    if patient.urgency in (Urgency.High, Urgency.Emergency):
        return patient.urgency.value
    raised = patient.urgency.value + (minute - patient.arrival) // 30
    return min(raised, Urgency.High.value)


def can_be_called(patient, minute, closing):
    if patient.arrival > minute:
        return False
    if patient.urgency == Urgency.Emergency:
        return patient.arrival < closing
    return minute < closing and minute - patient.arrival <= patient.patience


def call_times(patients, count, closing):
    calls = [-1] * 8
    open_places = list(range(count))
    now = 0
    worked = 0
    while True:
        waiting = [i for i in open_places if can_be_called(patients[i], now, closing)]
        if not waiting:
            # The next call can only be at the arrival of a patient.
            arrivals = [patients[i].arrival for i in open_places
                        if now < patients[i].arrival < closing]
            if not arrivals:
                return calls
            if min(arrivals) - now >= 15:
                worked = 0
            now = min(arrivals)
            continue

        chosen = min(waiting, key=lambda i: (-level_at(patients[i], now), patients[i].arrival, i))
        calls[chosen] = now
        open_places.remove(chosen)
        now += patients[chosen].treatment
        worked += patients[chosen].treatment

        emergency_waits = any(
            patients[i].urgency == Urgency.Emergency and can_be_called(patients[i], now, closing)
            for i in open_places
        )
        if worked >= 120 and not emergency_waits:
            now += 15
            worked = 0
