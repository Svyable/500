import sys, networkx as nx, itertools
cnf,amap,out=sys.argv[1:4]
m=set()
for line in open(out):
    if line.startswith('v'): m|={int(x) for x in line.split()[1:] if int(x)>0}
E=[(int(i),int(j)) for v,i,j in (l.split() for l in open(amap)) if int(v) in m]
G=nx.Graph(E)
print('n',G.number_of_nodes(),'m',G.number_of_edges(),'cubic',set(dict(G.degree()).values()),'conn',nx.is_connected(G),'girth',nx.girth(G))
D=dict(nx.all_pairs_shortest_path_length(G))
far=sum(1 for (a,b),(c,d) in itertools.combinations(G.edges(),2) if min(D[a][c],D[a][d],D[b][c],D[b][d])>=4)
print('far pairs',far)
