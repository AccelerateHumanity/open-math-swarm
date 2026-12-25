from gen import *
for lay,n0,L in [('PFFFQFPFFF',28,[((6,5,0),10),((8,7,0),12),((8,7,2),12),((10,9,4),14),((10,9,2),14)]),('PFFFFFPFFFFFFFQFFF',28,[((8,2,1),12),((8,4,1),12),((10,6,3),14),((10,4,1),14)]),('PFFFFFFQFPF',28,[((8,5,0),12),((10,7,2),14)]),
  ('BPBQQ',30,[((2,3,1),10),((2,1,3),10),((4,3,5),12),((4,5,1),12),((6,7,5),14)]),('BPFFFBQQ',30,[((4,3,1),12)])]:
    for z,C1 in L:
        cfg=Cfg(lay,n0,z); C2=C1+n0//2
        ok=[r for r in range(n0) if any(cfg.d(n0,r,c)>0 for c in range(n0)) and isinstance(joint(cfg,C1,C2,10,(r,)),list)]
        print(lay,z,C1,ok,flush=True)
