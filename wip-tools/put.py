import os,sys
x=open('/tmp/p/x.dream').read(); p='/home/user/dream/std/limbs.dream'; s=open(p).read()
x=x[x.index("const HALF"):]
i=s.index("const HALF"); l=s.index("@checked\npub fn shift_up(")
s=s[:i]+x.strip()+"\n\n"+s[l:]
open(p,'w').write(s)
