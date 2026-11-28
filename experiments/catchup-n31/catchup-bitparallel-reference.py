"""Independently validate exact parity-compressed all-deficit subset transforms.
Original even-total positions preserve gap parity = remaining-sum parity.
This is finite computational validation of an algebraic recurrence, not a proof
of CatchUp or a formalized equivalence theorem.
"""
from functools import lru_cache
from pathlib import Path
import json,time

def reverse32(v):
 v=((v>>1)&0x55555555)|((v&0x55555555)<<1)
 v=((v>>2)&0x33333333)|((v&0x33333333)<<2)
 v=((v>>4)&0x0f0f0f0f)|((v&0x0f0f0f0f)<<4)
 v=((v>>8)&0x00ff00ff)|((v&0x00ff00ff)<<8)
 return ((v>>16)|(v<<16))&0xffffffff

def table(n):
 out=[0]*(1<<n);out[0]=0xfffe0000
 odds=sum(1<<(x-1) for x in range(1,n+1,2))
 for mask in range(1,1<<n):
  p=(mask&odds).bit_count()&1
  acc=0xffff0000
  remaining=mask
  while remaining:
   bit=remaining&-remaining;remaining-=bit;x=bit.bit_length()
   child=out[mask^bit]
   q=p^(x&1);j=(x-p)//2;d=j+q
   half=(0xffff<<d)&0xffff
   same=((child&(0xffffffff if q else 0xfffefffe))<<d)&(half*0x10001)
   bound=((1<<(j+1))-1)*0x10001
   catch=(reverse32(child)>>(15-j))&bound
   c=same|catch
   acc=((acc|c)&0xffff)|((acc&c)&0xffff0000)
  out[mask]=acc
 return out

def audit(n):
 @lru_cache(None)
 def direct(R,g):
  if not R:return 0 if g==0 else -1
  if sum(R)<g:return -1
  return max(-direct(R[:i]+R[i+1:],x-g) if x>=g else direct(R[:i]+R[i+1:],g-x) for i,x in enumerate(R))
 tic=time.monotonic();a=table(n);checked=0
 for mask,packed in enumerate(a):
  R=tuple(i+1 for i in range(n) if mask>>i&1);p=sum(R)&1
  for g in range(p,32,2):
   i=g//2;w=packed>>i&1;l=packed>>(i+16)&1
   assert not(w and l)
   val=1 if w else -1 if l else 0
   expected=direct(R,g)
   assert val==expected,(n,R,g,val,expected,hex(packed))
   checked+=1
 return {'n':n,'subsets':1<<n,'parity_states_compared':checked,'direct_cached_states':direct.cache_info().currsize,'elapsed_seconds':time.monotonic()-tic,'even_total_full_interval_value':(1 if a[-1]&1 else -1 if a[-1]>>16&1 else 0) if (n*(n+1)//2)%2==0 else None}
if __name__=='__main__':
 out={'scope':'finite exact transform audit, not asymptotic proof','audits':[audit(n) for n in range(1,11)]}
 Path('/workspace/scratch/catchup-bitparallel-reference-results.json').write_text(json.dumps(out,indent=2))
 print(json.dumps(out,indent=2))
