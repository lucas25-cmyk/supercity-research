"""Build a self-contained reader demonstration from the checked files."""
from pathlib import Path
p=Path(__file__).resolve().parent
s=(p/'viewer4.template').read_text()
for f in ['four.json','fourTrees.json']:
    s=s.replace('@@'+f+'@@',(p/f).read_text().strip())
(p/'TwoBits.html').write_text(s)
