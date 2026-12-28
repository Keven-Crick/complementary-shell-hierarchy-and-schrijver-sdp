"""Wave 18, pure Python. No optimizer is needed to check a submitted certificate."""
import sys,json,copy
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
import phase,boundary,joint
from inherited import ck,F
lengths=[88,264,334,1198,1202,1210,1218,1230,1238,1258,1278,1280,1282,1292,1300,1302,1312,1322,1342,1362,1364,1408,1428,1448,3334,3468,3640]
strip=[(p,r) for p in range(4,16) for r in range(p//4+1)]
def make():
    return dict(strip=[boundary.strip(*v) for v in strip],reverse=boundary.example18(),
       contact=[joint.build(*v) for v in joint.cases],phases=[phase.make(n)for n in lengths],
       failed=[phase.make(n)for n in (136,536,2136)])
def reject(fn,obj,why):
    try:fn(obj)
    except ValueError as e:
        ck(e.args[0]==why,('unexpected',e,why));return 1
    raise ValueError('accepted '+why)
def test(d):
    ck(set(d)=={'strip','reverse','contact','phases','failed'},'keys')
    ck([(v['d']//2,v['n']-3*(v['d']//2))for v in d['strip']]==strip,'strip manifest')
    ck([[v['m'],v['n'],v['a']]for v in d['contact']]==joint.cases,'family manifest')
    ck([t['n']for t in d['phases']]==lengths and [t['n']for t in d['failed']]==[136,536,2136],'lengths')
    count=0
    for v in d['strip']:
        boundary.check_strip(v)
        for name,why in [('dual','Plotkin'),('t','triple normalization')]:
            count+=reject(boundary.check_strip,dict(v,**{name:0}),why)
        count+=reject(boundary.check_strip,dict(v,words=[0,1,2]),'distance')
    print('Plotkin, both PSDs and local separation',len(strip))
    v=d['reverse'];boundary.check18(v)
    for name in ['lp','sdp']:
        u=copy.deepcopy(v);u[name]['U']=0
        count+=reject(boundary.check18,u,'three point dual')
    u=copy.deepcopy(v);u['sdp']['eta']=0
    count+=reject(boundary.check18,u,'price sign')
    print('18,8',v['lp']['U'],v['sdp']['U'])
    for v in d['contact']:
        joint.verify(v);print('simultaneous',v['m'],v['n'],v['after']['k'])
        u=copy.deepcopy(v);u['after']['w']=0
        count+=reject(joint.verify,u,'price')
        u=copy.deepcopy(v);u['after']['u'][0]=0
        count+=reject(joint.verify,u,'mass')
        u=copy.deepcopy(v);u['rows']['old'][0]=0
        count+=reject(joint.verify,u,'menu')
        if v['after']['k']!='old':
            u=copy.deepcopy(v);u['after']=dict(v['before'],k=v['after']['k'])
            count+=reject(joint.verify,u,'budget')
    for v in d['phases']:
        phase.verify(v)
        u=copy.deepcopy(v);u['mass'][0][1]=0
        count+=reject(phase.verify,u,'mass')
        count+=reject(phase.verify,dict(v,w=[0]*len(v['w'])),'dual')
        if v['n'] in (88,264):ck(F(v['x'][4])*(v['n']+phase.C(v['n'],3))==1,'perfect')
    for v in d['failed']:
        ck(F(v['x'][4])*(v['n']+phase.C(v['n'],3))==1,'formal')
        n=v['n'];A=phase.J(n,5);B=phase.J(n-3,5);T=phase.C(n,3)
        ratio=F(A*(n+T),phase.C(n,5)+n*A+T*(A-B))
        ck(ratio=={136:F(225446,225647),536:F(169715328,169724851),2136:F(129676173864,129676629473)}[n]<1,'average')
        count+=reject(phase.verify,v,('terminal',2))
    for n in range(48,401,2):
        h=phase.hull(n)
        for r in range(n//4+1):
            for (i,x),(j,y) in zip(h,h[1:]):
                if i<=r<=j:
                    ck((j-i)*phase.H(n,r)<=(j-r)*x+(r-i)*y,'period')
                    break
    print('d8 matched',len(lengths),'shifts',sum(i+1 for i in lengths),'failed Lloyd lifts',len(d['failed']))
    print('PASS',count,'expected rejections')
def unique(pairs):
    ck(len(dict(pairs))==len(pairs),'duplicate field')
    return dict(pairs)
def invalid(v):raise ValueError('noninteger token')
if __name__=='__main__':
    if sys.argv[1:]==['--emit']:
        print(json.dumps(make(),default=str,separators=(',',':')));sys.exit()
    ck(sys.argv[1:]in ([],['--stdin']),'arguments')
    s=sys.stdin.read() if sys.argv[1:] else Path(__file__).with_name('cert.json').read_text()
    data=json.loads(s,object_pairs_hook=unique,parse_float=invalid,parse_constant=invalid)
    ck(data==json.loads(json.dumps(make(),default=str)),'canonical record')
    test(data)
