"""Compare reruns to preserved reference text. Only the Python version is ignored."""
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Run without -O")
here = Path(__file__).resolve().parent
ref = here.parent / "reference"
logs = Path(sys.argv[1])


def match(name, actual, skip_version=False):
    expected = (ref / (name + ".txt")).read_text().strip().splitlines()
    if skip_version:
        assert expected[0].startswith("Python ") and actual[0].startswith("Python ")
        print("Python in the original log and this run", expected[0], actual[0])
        actual, expected = actual[1:], expected[1:]
    assert actual == expected, name
    print(name, len(actual), "output lines match")


match("verification", (logs/"exact.log").read_text().strip().splitlines(), True)
match("audit", (logs/"replay.log").read_text().strip().splitlines())
sections = {}
for line in (logs/"supporting.log").read_text().strip().splitlines():
    if line.startswith("Checking "):
        key = line.split()[1]
        sections[key] = []
    else:
        sections[key].append(line)
assert list(sections) == ["ratios", "all_powers", "norm_tables", "norm_general", "ratio_voting"]
for name, lines in sections.items():
    if name != "ratio_voting":
        match(name, lines)
    else:
        assert len(lines) > 0
        print(name, "illustrative LP example executed, no reference log")
print((logs/"tickets.log").read_text().strip())
