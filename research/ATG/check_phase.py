"""Static, labelled-edge checks, Python 3.10+ standard library only."""
from collections import defaultdict, deque
from itertools import product, permutations, combinations
from math import sqrt

def check(ok):
    if not ok:
        raise ValueError("check failed")

# Entry (u,v,L,g,option).  g is the initial pair, option is (pair,colour)
# for a possible transfer. Pair numbers 0,1 stand for {1,2},{3,4}.
pairs = ((1,2),(3,4))
def partial_ok(data, colors):
    if len(data)!=len(colors):return False
    used=set()
    for (u,v,L,g,opt),z in zip(data,colors):
        if z is None:continue
        if z not in L or (u,z) in used or (v,z) in used:return False
        used.update([(u,z),(v,z)])
    return True

def components(data,active,g):
    inc=defaultdict(list)
    rem={i for i in active if data[i][3]==g}
    for i in sorted(rem):
        for v in data[i][:2]:inc[v].append(i)
    check(all(len(t)<=2 for t in inc.values()))
    while rem:
        start=next((v for v,a in inc.items() if len(a)==1 and a[0] in rem),None)
        cycle=start is None
        if cycle:start=data[min(rem)][0]
        es=[];vs=[start]
        while True:
            i=next((j for j in inc[vs[-1]] if j in rem),None)
            if i is None:break
            es.append(i);rem.remove(i)
            a,b=data[i][:2];vs.append(a if b==vs[-1] else b)
        yield es,vs,cycle

def build(data):
    # Return demands and an incompatibility graph on transfer candidates.
    gaps=[];ports={};free=0;seen=set()
    for i,(u,v,L,g,opt) in enumerate(data):
        check(u!=v and len(L)==len(set(L)) and set(pairs[g])&set(L))
        if opt is None:continue
        h,z=opt
        check(h!=g and z in L and z in pairs[h] and set(pairs[g])<=set(L))
        check(u not in seen and v not in seen)
        seen.update((u,v))
    for g in range(2):
        for es,vs,cycle in components(data,range(len(data)),g):
            n=len(es)
            for v in vs:ports[g,v]=None
            pins={}
            for t,i in enumerate(es):
                allowed=set(pairs[g])&set(data[i][2])
                if len(allowed)==1:pins[t]=pairs[g].index(next(iter(allowed)))
            if not cycle:
                if pins:
                    a,b=min(pins),max(pins)
                    # ('pin', forbidden bit for an arriving edge)
                    ports[g,vs[0]]=('pin',pins[a]^(a%2))
                    ports[g,vs[-1]]=('pin',pins[b]^((n-1-b)%2))
                else:
                    # ('free', component id, parity of the terminal edge)
                    ports[g,vs[0]]=('free',free,0)
                    ports[g,vs[-1]]=('free',free,(n-1)%2)
                    free+=1
            if cycle and not pins and n%2:gaps.append(es)
            pp=sorted(pins)
            if cycle and pins:pp.append(pp[0]+n)
            for a,b in zip(pp,pp[1:]):
                if pins[a%n]^pins[b%n] != (b-a)%2:
                    gaps.append([es[j%n] for j in range(a+1,b)])
    demands=[];requests={}
    for gap in gaps:
        block=[]
        for i in gap:
            u,v,L,g,opt=data[i]
            if opt is None:continue
            h,z=opt;bit=pairs[h].index(z);req={}
            for x in (u,v):
                p=ports.get((h,x),'absent')
                if p is None:break
                if p=='absent':continue
                if p[0]=='pin':
                    if p[1]==bit:break
                else:
                    val=bit^1^p[2]
                    if req.setdefault(p[1],val)!=val:break
            else:
                block.append(i);requests[i]=req
        demands.append(block)
    conflict=set()
    for i,j in combinations(sorted(requests),2):
        if any(requests[j].get(x,a)!=a for x,a in requests[i].items()):
            conflict.add((i,j))
    check(all(sum(i in c for c in conflict)<=2 for i in requests))
    return demands,conflict

def choose(blocks,conflict):
    def rec(k,sel):
        if k==len(blocks):
            yield tuple(sel)
            return
        for x in blocks[k]:
            if all(tuple(sorted((x,y))) not in conflict for y in sel):
                yield from rec(k+1,sel+[x])
    yield from rec(0,[])

def complete(data,chosen):
    """Independent check of feasibility by edgewise two-colour propagation."""
    chosen=set(chosen)
    out=[(u,v,(op[1],),op[0],None) if i in chosen else (u,v,L,g,op)
         for i,(u,v,L,g,op) in enumerate(data)]
    col=[None]*len(data)
    for g in (0,1):
        for es,vs,cyc in components(out,range(len(out)),g):
            for b in (0,1):
                for a,i in enumerate(es):col[i]=pairs[g][b^(a%2)]
                if partial_ok(out,col):break
            else:return None
    check(partial_ok(data,col))
    return tuple(col)

def phase_test(data):
    D,H=build(data)
    ok=set(choose(D,H));count=0
    for s in product(*D):
        count+=1
        check((s in ok)==(complete(data,s) is not None))
    return [len(a) for a in D],len(H),count,len(ok)

# A formula is a list of blocks of signed variable names. At each variable
# there are two positive and two negative occurrences, giving a four-cycle.
def module(formula):
    rows=[]; bylit=defaultdict(list);N=0;ends=[]
    def edge(u,v,L,r,z): rows.append((u,v,tuple(L),r,z))
    for block in formula:
        k=len(block);stem=N;N+=2*k+2
        ends.append((stem,N-1))
        for t in range(k+1):
            L=(1,3,4) if t==0 else (2,3,4) if t==k else (1,2,3)
            edge(stem+2*t,stem+2*t+1,L,0,4 if t in (0,k) else 2)
        for t,x in enumerate(block):
            u=stem+2*t+1
            bylit[x].append((u,u+1))
            edge(u,u+1,(1,2,3 if x>0 else 4),2,1)
        edge(stem,N-1,(1,3,4),1,3)
    for j,(u,v) in enumerate(ends):
        edge(v,ends[(j+1)%len(ends)][0],(1,3,4),2,1)
    for x in sorted(set(map(abs,bylit))):
        check(len(bylit[x])==len(bylit[-x])==2)
        for i,j in product(range(2),repeat=2):
            edge(bylit[x][i][j],bylit[-x][j][i],(1,3,4),1,3)
    return rows

def to_input(rows):
    ans=[]
    for u,v,L,r,z in rows:
        g=r if r<2 else int(not (1 in L and 2 in L))
        opt=(1,next(x for x in L if x in (3,4))) if r==2 and g==0 else None
        ans.append((u,v,L,g,opt))
    return ans

def inspect(rows,subcubic=False):
    nb=defaultdict(set);seen=set()
    for u,v,L,r,z in rows:
        check(u!=v and v not in nb[u] and len(set(L))==3 and z in L)
        nb[u].add(v);nb[v].add(u)
        for t in (u,v):
            for a in (('row',r),('col',z)):
                check((t,a) not in seen)
                seen.add((t,a))
    check(max(map(len,nb.values()))==3)
    if not subcubic:check(all(len(a)==3 for a in nb.values()))
    root=next(iter(nb));part={root:0};q=[root];bip=True
    for v in q:
        for w in nb[v]:
            if w not in part:part[w]=part[v]^1;q.append(w)
            if part[w]==part[v]:bip=False
    check(len(part)==len(nb))
    girth=len(nb)+1
    for s in nb:
        dist={s:0};parent={s:None};Q=deque([s])
        while Q:
            v=Q.popleft()
            if 2*dist[v]>=girth:continue
            for w in nb[v]:
                if w not in dist:
                    dist[w]=dist[v]+1;parent[w]=v;Q.append(w)
                elif parent[v]!=w:girth=min(girth,1+dist[v]+dist[w])
    return len(nb),len(rows),bip,girth

def fixed_possible(rows):
    """All allowed named colours on rows 0,1, full lists on row 2."""
    slots=[];used=defaultdict(set)
    for u,v,L,r,z in rows:
        options=set(L) if r==2 else set(L)&set(pairs[r])
        slots.append((u,v,options))
    def go(left):
        if not left:return True
        free=[(slots[i][2]-used[slots[i][0]]-used[slots[i][1]],i) for i in left]
        domain,i=min(free,key=lambda p:len(p[0]))
        v,w,_=slots[i]
        for x in domain:
            used[v].add(x);used[w].add(x)
            if go(left-{i}):return True
            used[v].remove(x);used[w].remove(x)
        return False
    return go(set(range(len(rows))))

bad=[[1,1,2],[-1,-1,2],[-2,3,3],[-2,-3,-3]]
yes=[[1,1,2],[-1,-1,-2],[2,3,3],[-2,-3,-3]]
four=[[1,1,2,2],[-1,-1,3,3],[-2,-2,-3,-3]]

def lift(rows,size=3):
    # K3,3 or the Heawood graph, minus one edge plus two arms.
    n=1+max(max(x[:2]) for x in rows);out=[]
    step={3:[0,1,2],7:[0,1,3]}[size]
    for u,v,L,r,z in rows:
        if r!=1:out.append((u,v,L,r,z));continue
        out.extend([(u,n,L,1,3),(n+size,v,L,1,3)])
        for i,j in product(range(size),repeat=2):
            if (i,j)==(0,0):continue
            k=(j-i)%size
            if k not in step:continue
            s=[1,2,0][step.index(k)]
            out.append((n+i,n+size+j,(1,3,4),s,[1,3,4][s]))
        n+=2*size
    return out

def all_orders(base):
    # 36 ordered choices. Every base edge can host one module.
    # Ring of 12 K3,3 copies. Shift just the edge (0,0) to next copy.
    edges=[]
    for t,i,j in product(range(12),range(3),range(3)):
        u=6*t+i;v=6*((t+int(i==j==0))%12)+3+j
        edges.append((u,v,(1,2,3),(i+j)%3,1+(i-j)%3))
    inspect(edges)
    n=72;allrows=[];cases=0
    for p,A in product(permutations(range(3)),combinations(range(1,5),2)):
        idx=next(i for i,e in enumerate(edges) if e[3]==p[2] and e[4] in A)
        u,v,_,_,a=edges.pop(idx)
        tr={1:a,2:next(t for t in A if t!=a)}
        tr[3],tr[4]=sorted({1,2,3,4}-set(A))
        q=next(j for j,(s,t,L,r,z) in enumerate(base) if r==2 and L==(1,3,4))
        for j,(s,t,L,r,z) in enumerate(base):
            role=p[r];actual=tr[z];Ls=tuple(tr[x] for x in L)
            if j==q:
                allrows.extend([(n+s,u,Ls,role,actual),(n+t,v,Ls,role,actual)])
            else:allrows.append((n+s,n+t,Ls,role,actual))
        n+=32;cases+=1
    check(cases==36)
    return inspect(edges+allrows)

def cube_test():
    # 2 gaps of length 8, both contain four pairs of like requests.
    F=[[1,1,2,2,3,3,4,4],[-1,-1,-2,-2,-3,-3,-4,-4]]
    rows=module(F);data=to_input(rows)
    D,H=build(data)
    blocks=[a[j:j+4] for a in D for j in (0,4)]
    picks=next(choose(blocks,H))
    choices=list(product(picks[:2],picks[2:]))
    words=[]
    for s in choices:
        col=complete(data,s);check(col is not None)
        # A free receiver needs one phase for all representatives, including
        # those not used in this word. Unused free phases cannot be reselected.
        col=list(col)
        for i,(u,v,L,r,z) in enumerate(rows):
            if r!=1:continue
            need={7-data[j][-1][1] for j in picks if {u,v}&set(data[j][:2])}
            if need:
                check(len(need)==1)
                col[i]=next(iter(need))
        check(partial_ok(data,col))
        words.append(tuple(col))
    support=[{i for i in range(len(rows)) if x[i]!=y[i]}
             for x,y in [(words[0],words[2]),(words[0],words[1])]]
    check(not support[0]&support[1])
    check(all((words[0][i],words[1][i])==(words[2][i],words[3][i])
              or (words[0][i],words[2][i])==(words[1][i],words[3][i])
              for i in range(len(rows))))
    return picks,[len(v) for v in support]

def sample():
    from random import Random
    random=Random(76)
    totals=[0,0,0,0]
    for _ in range(600):
        n=random.choice([6,8,10,12,14]);vs=list(range(n));random.shuffle(vs)
        data=[]
        for i in range(n):
            g=i%2
            L=tuple(sorted(random.sample(range(1,5),3)))
            data.append((i,(i+1)%n,L,g,None))
        for u,v in zip(vs[::2],vs[1::2]):
            g=random.randrange(2)
            z=random.choice(pairs[1-g])
            data.append((u,v,tuple(sorted(pairs[g]+(z,))),g,(1-g,z)))
        D,H=build(data)
        expect=set(choose(D,H))
        check(all(complete(data,s) is not None for s in expect))
        # Independent check: for every simultaneous move in the permitted
        # model (one per unmet gap), actual edge colours must agree.
        dims,ne,count,pos=phase_test(data)
        totals[0]+=1;totals[1]+=bool(D);totals[2]+=count;totals[3]+=pos
    return totals

def small_odd_tests():
    # Independently solve the direct list assignment by backtracking after
    # each possible transfer inside a single gap. Check all signs on two paths.
    counters=[0,0]
    for n in (3,5,7):
        for pinned in (False,True):
            for signs in product([3,4],repeat=n//2):
                a=[(i,(i+1)%n,(1,2),0,None) for i in range(n)]
                if pinned:a[-1]=(n-1,0,(1,),0,None)
                for j,z in enumerate(signs):
                    a[2*j]=(2*j,2*j+1,(1,2,z),0,(1,z))
                # Connect the candidate endpoints by a path via the last
                # vertex; another endpoint pair is joined by one edge.
                a.extend([(0,n-1,(3,4),1,None),(n-1,1,(3,4),1,None)])
                if n>=5:a.append((2,3,(3,4),1,None))
                demands,conflict=build(a)
                check(len(demands)==1)
                accepted=set(demands[0])
                for i in range(0,n-1,2):
                    domains=[]
                    for j,(_,_,L,g,op) in enumerate(a):
                        domains.append([op[1]] if i==j else list(set(L)&set(pairs[g])))
                    ok=any(partial_ok(a,w) for w in product(*domains))
                    check(ok==(i in accepted))
                    counters[0]+=1;counters[1]+=ok
    return counters

def trees(blocks, paired):
    """Sections 5.4 and 5.5. Each row has an unrestricted solution.
    inner[e]=(variable, value at 0, value at 1), with 0 for constants.
    The ordinary edge colours in this example are 1,2,3."""
    rows=[];inner={};paths={};seen=defaultdict(int);ends=[]
    ids=iter(range(10**8))
    def edge(u,v,r,z,L=(1,2,3),spec=None):
        if spec is not None:inner[len(rows)]=spec
        rows.append((u,v,L,r,z))
    def leaf(u,r,z,relax=False):
        v=next(ids)
        edge(u,v,r,4 if relax else z,{1:(1,3,4),2:(2,3,4),3:(1,2,3)}[z],(0,z,z))
        return v
    for j in sorted({abs(lit) for c in blocks for lit in c}):
        x=paths[j]=[next(ids) for _ in range(6)]
        for i,(l,z,w) in enumerate(zip(("134","124","123","124","234"),
                                       (1,2,1,4,2),(1,4,2,1,2))):
            edge(x[i],x[i+1],1+i%2,z,tuple(map(int,l)),(j,z,w))
    for c in blocks:
        q=[next(ids)]
        for lit in c:
            x=paths[abs(lit)]
            if paired:
                check(lit>0 and seen[lit]==0)
                a,b=next(ids),next(ids)
                q.extend((a,b))
                edge(a,x[1],3,3);edge(b,x[2],3,3)
            else:
                s=seen[lit];check(s<2)
                if s:q.append(next(ids));leaf(q[-1],3,3)
                a,b=next(ids),next(ids)
                q.extend((a,b))
                edge(a,x[(1 if lit>0 else 3)+s],3,3)
                if s:q.append(next(ids));leaf(q[-1],3,3)
            seen[lit]+=1
        q.append(next(ids))
        for i,(a,b) in enumerate(zip(q,q[1:])):edge(a,b,1+i%2,1+i%2)
        leaf(q[0],3,3);leaf(q[-1],3,3)
        ends.append((leaf(q[0],2,2),leaf(q[-1],2,1,True)))
    if paired:
        check(len(ends)==2)
        edge(ends[0][0],ends[1][0],3,3,spec=(0,3,3))
    else:
        check(all(seen[j]==seen[-j]==2 for j in paths))
        for i,(_,a) in enumerate(ends):
            edge(a,ends[(i+1)%len(ends)][0],3,3,spec=(0,3,3))
    info=inspect(rows,True)
    # Rebuild the initial pairs from the actual lists and fixed colours.
    data=[]
    for e,(j,z,w) in inner.items():
        u,v,L,_,_=rows[e]
        g=0 if j else (z-1)//2
        opt=(1,4) if j and 4 in (z,w) else None
        data.append((u,v,L,g,opt))
    gaps,H=build(data)
    check(len(gaps)==len(paths) and all(len(b)==2 for b in gaps) and not H)
    return rows,inner,info

def forest_extend(rows,inner,bits):
    """Direct tree DP, unrelated to computing a truth value of a clause."""
    fixed=[None]*len(rows);used=defaultdict(set);adj=defaultdict(list)
    for e,(u,v,L,_,_) in enumerate(rows):
        if e in inner:
            j,z,w=inner[e]
            color=w if j and bits[j-1] else z
            fixed[e]=color
            used[u].add(color);used[v].add(color)
        else:
            adj[u].append((v,L));adj[v].append((u,L))
    check(partial_ok(rows,fixed))
    unseen=set(adj);sizes=[];ok=True
    while unseen:
        root=min(unseen);unseen.remove(root)
        order=[root];parent={root:None};children=defaultdict(list)
        for u in order:
            for v,L in adj[u]:
                if v==parent[u]:continue
                check(v in unseen)
                unseen.remove(v);order.append(v);parent[v]=u
                children[u].append((v,L))
        sizes.append(len(order)-1)
        possible={}
        for u in reversed(order):
            dom=[set(L)&possible[v] for v,L in children[u]]
            possible[u]=set()
            for colors in product(*dom):
                if len(set(colors))!=len(colors) or set(colors)&used[u]:continue
                possible[u].update({0,1,2,3,4}-used[u]-set(colors))
        if 0 not in possible[root]:ok=False
    return ok,sorted(sizes)

def binary_trees(rows,inner):
    """Extract forbidden patterns from actual components. The formula
    used to construct the input is never supplied to this function."""
    at=defaultdict(set)
    remaining=set(range(len(rows)))-set(inner)
    for i,(u,v,*_) in enumerate(rows):
        at[u].add(i);at[v].add(i)
    n=max(j for j,_,_ in inner.values())
    clauses=[]
    while remaining:
        edges=[min(remaining)];remaining.remove(edges[0]);touch=set()
        for i in edges:
            for v in rows[i][:2]:
                for e in at[v]:
                    if e in remaining:
                        remaining.remove(e);edges.append(e)
                    if e in inner:touch.add(e)
        js=sorted({inner[e][0] for e in touch if inner[e][1]!=inner[e][2]})
        if len(js)>2:return None
        sub=edges+sorted(touch)
        rs=[rows[e] for e in sub];fixed={i:inner[e] for i,e in enumerate(sub) if e in touch}
        for p in product((0,1),repeat=len(js)):
            bits=[0]*n
            for j,b in zip(js,p):bits[j-1]=b
            if not forest_extend(rs,fixed,bits)[0]:
                clauses.append(tuple(-j if b else j for j,b in zip(js,p)))
    if () in clauses:return clauses,None
    signed=list(range(1,n+1))+list(range(-n,0))
    reach={j:{j} for j in signed}
    for c in clauses:
        a,b=c[0],c[-1]
        reach[-a].add(b);reach[-b].add(a)
    for i in signed:
        for j in signed:
            if i in reach[j]:reach[j].update(reach[i])
    if any(-j in reach[j] and j in reach[-j] for j in signed):return clauses,None
    # Reachable set size decreases strictly between distinct SCCs.
    # Use an SCC-constant tie break.
    def key(j):return (-len(reach[j]),min(i for i in reach[j] if j in reach[i]))
    bits=[int(key(j)>key(-j)) for j in range(1,n+1)]
    check(forest_extend(rows,inner,bits)[0])
    return clauses,bits

def cubic_forest(rows,inner):
    n=1+max(max(r[:2]) for r in rows)
    m=max(j for j,_,_ in inner.values())
    base=defaultdict(list)
    for e,(u,v,L,r,z) in enumerate(rows):
        for w in (u,v):base[w].append(e)
    out=[];fixed={}
    for copy in range(4):
        for e,(u,v,L,r,z) in enumerate(rows):
            if e in inner:
                j,a,b=inner[e]
                fixed[len(out)]=(j+m*copy if j else 0,a,b)
            out.append((u+n*copy,v+n*copy,L,r,z))
    for w,edges in base.items():
        missing=sorted({1,2,3}-{rows[e][3] for e in edges})
        if not missing:continue
        if len(edges)==1:
            cols=(1,2) if inner[edges[0]][1]==3 else (3,4)
        elif not any(e in inner for e in edges):
            cols=(4,)
        else:
            check(all(e in inner for e in edges))
            avail={1,2}-{inner[e][1] for e in edges}
            check(len(avail)==1)
            cols=tuple(avail)
        check(len(missing)==len(cols))
        for j,(r,z) in enumerate(zip(missing,cols)):
            L={1:(1,3,4),2:(2,3,4),3:(1,2,3),4:(1,2,4)}[z]
            for i in range(2):
                fixed[len(out)]=(0,z,z)
                out.append((w+n*i,w+n*(2+(i+j)%2),L,r,z))
    info=inspect(out)
    check(info[2])
    return out,fixed,info

def check_trees():
    for name,F in [('negative',bad),('positive',yes),
                   ('distinct',[[1,2,3],[1,4,5],[2,4,6],[3,5,6],
                                [-1,-2,-3],[-1,-4,-5],[-2,-4,-6],[-3,-5,-6]])]:
        rows,inner,info=trees(F,False)
        check(info[2])
        count=total=0;good=None;wrong=None
        for bits in product((0,1),repeat=max(map(abs,sum(F,[])))):
            ok,sizes=forest_extend(rows,inner,bits)
            check(len(sizes)==len(F) and max(sizes)<=16)
            check(ok==all(any(bits[abs(x)-1]==int(x>0) for x in c) for c in F))
            if ok:good=bits
            else:wrong=bits
            count+=ok;total+=1
        print("formula forest",name,info,sizes,count,"of",total)
        binary=binary_trees(rows,inner)
        if name=='distinct':check(binary is None)
        else:
            clauses,bits=binary
            check(bool(count)==(bits is not None))
            print("binary trees",name,clauses,bits)
        large,fixed,info=cubic_forest(rows,inner)
        if name!='distinct':
            cls,sol=binary_trees(large,fixed)
            check(len(cls)==4*len(clauses) and (sol is not None)==bool(count))
        for bits in (wrong,good):
            if bits is None:continue
            result,lens=forest_extend(large,fixed,bits*4)
            check(result==(bits==good) and lens==sorted(4*sizes))
        if good and wrong:check(not forest_extend(large,fixed,good*3+wrong)[0])
        print("cubic forest",name,info,"components",len(lens))
    for n,k in [(3,2),(64,16)]:
        F=[[1,n+1] if n==3 else list(range(1,k+1))]
        F.append([i for i in range(1,2*n+1) if i not in F[0]])
        rows,inner,info=trees(F,True)
        check(info[2])
        labels=(product((0,1),repeat=2*n) if n==3 else
                (tuple(int(i in t) for i in range(1,2*n+1))
                 for t in ([],[1],[k+1],[1,k+1],list(range(1,2*n+1)))))
        total=count=0
        for bits in labels:
            ok,sizes=forest_extend(rows,inner,bits)
            check(ok==all(any(bits[i-1] for i in c) for c in F))
            count+=ok;total+=1
        print("two trees",n,k,info,sizes,count,"of",total)

def two_cut_test():
    # n=3. Positions x0,y0 form the first block, the others form the second.
    # Construct factors at the two cuts and check every entry, including zeroes.
    alphabet=list(product((0,1),repeat=3))
    terms=[[],[]]
    for fixed,free in [((0,),1),((1,2),0)]:
        for x,y in product(alphabet,repeat=2):
            if any(x[i] or y[i] for i in fixed+(free,)):continue
            def half(left,right,neq):
                return {(u,v) for u,v in product(alphabet,repeat=2)
                        if all((u[i],v[i])==(left[i],right[i]) for i in range(3) if i!=free)
                        and (u[free]!=v[free])==neq}
            terms[0].append((half(x,y,False),half(y,x,False)))
            terms[1].append((half(x,y,True),half(y,x,True)))
    zero={((0,0,0),(0,0,0))}
    terms[0].append((zero,zero))
    nnz=cancel=0
    for a,b,c,d in product(alphabet,repeat=4):
        f=(a==c and b==d and (not (a[0] or b[0]) or not any(a[1:]+b[1:])))
        v=sum((a,d) in s and (b,c) in t for s,t in terms[0])
        w=sum((a,b) in s and (d,c) in t for s,t in terms[1])
        check((v+w)%2==f)
        nnz+=f;cancel+=bool((a!=c or b!=d) and v%2 and w%2)
    check(nnz==19 and cancel>0)
    print("two cuts",list(map(len,terms)),"entries",8**4,"ones",nnz,"off-diagonal cancellation",cancel)

if __name__=='__main__':
    for name,F in [('negative',bad),('positive',yes),('four',four)]:
        rows=module(F);Q=inspect(rows)
        stats=phase_test(to_input(rows));ans=fixed_possible(rows)
        check(ans==(name!='negative') and ans==bool(stats[-1]))
        check(not Q[2] and Q[3]>=4)
        print(name,Q,stats,'fixed?',ans)
    for size in (3,7):
        large=lift(module(bad),size)
        print("lift",inspect(large),phase_test(to_input(large)))
        check(not phase_test(to_input(large))[-1])
        check(inspect(large)[3]>=(6 if size==7 else 4))
    print("all orders",all_orders(module(bad)))
    print("two tags:",cube_test())
    print("fixed seed",sample())
    print("odd cycles",small_odd_tests())
    check_trees()
    two_cut_test()
    for n in (20,21,29,32,64,128,256):
        gap=(2*sqrt(2)-1-sqrt(3))*n-2
        penalty=sqrt(2)-2/sqrt(3)
        print("n",n,"gap",round(gap,5),"bound",round(min(1,2**(-gap/2)),8),
              "gap if 3 fixed",round(gap-3*penalty,5),
              "gap if n/4 fixed",round(gap-n*penalty/4,5))
