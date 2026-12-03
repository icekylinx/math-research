#!/usr/bin/env python3
"""Check the principal evaluator and regenerate every middle-range inequality."""
import argparse
from decimal import Decimal
from multiprocessing import Pool
from pathlib import Path
import subprocess
import sys
HERE=Path(__file__).resolve().parent
def regenerate(row):
    from panel import calc
    lo,hi=row[:2]
    values=calc(lo,hi,dynamic=(lo>=92))
    if tuple(row[2:])!=tuple(values):
        raise ArithmeticError(f'{lo} to {hi}: recorded {tuple(row[2:])}, regenerated {values}')
    a,b,e,c,m=values
    assert a-b-c*e>=m>Decimal('.001')
    return lo,hi,m
def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--jobs',type=int,default=3)
    args=ap.parse_args();assert args.jobs>=1
    grid=HERE/'middle_panels.tsv'
    rows=[tuple(map(Decimal,r.split())) for r in grid.read_text().splitlines()[1:]]
    assert rows[0][0]==50 and rows[-1][1]==1500 and all(l<h for l,h,*_ in rows)
    assert all(l[1]==r[0] for l,r in zip(rows,rows[1:]))
    for check in ('check_virtual_principal.py','check_log_count.py','check_jensen_anchor.py'):
        subprocess.run([sys.executable,str(HERE/check)],check=True)
    with Pool(args.jobs) as pool:
        result=list(pool.imap(regenerate,rows))
    for l,r in ((50,92),(92,1500),(50,1500)):
        sub=[row for row in result if l<=row[0] and row[1]<=r]
        lo,hi,minimum=min(sub,key=lambda row:row[-1])
        print(f'PASS {len(sub)} complete panels on [{l},{r}], minimum {minimum} on [{lo},{hi}]',flush=True)
if __name__=='__main__':main()
