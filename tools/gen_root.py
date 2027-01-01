#!/usr/bin/env python3
"""Write MinCostFlowRandomizedNearLinear.lean so that it imports every file of the library except the
two comparator files. With --check, only report."""
import pathlib
import sys

NAME = 'MinCostFlowRandomizedNearLinear'
root = pathlib.Path(__file__).resolve().parent.parent
mods = sorted('.'.join(p.relative_to(root).with_suffix('').parts)
              for p in (root / NAME).rglob('*.lean')
              if p.parent != root / NAME / 'Comparator')
text = 'module\n\n' + ''.join(f'public import {m}\n' for m in mods)
out = root / f'{NAME}.lean'
if '--check' in sys.argv:
    if not out.exists() or out.read_text() != text:
        sys.exit(f'{NAME}.lean does not import exactly the files under {NAME}/; run tools/gen_root.py')
else:
    out.write_text(text)
    print(f'{len(mods)} modules')
