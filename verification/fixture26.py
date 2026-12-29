from itertools import combinations
X=(85,87,88,91,92,93,98,99,100,101)
Y=(81,83,89,90,94,95,96,97,104,105)
patch=({(91,92),(91,93)},{(98,99),(99,100)},{(95,96),(95,97)})
singles=[{1,2},{3,4},{5,6},set(),set()]
holes=[*patch,set(combinations(X,2))-patch[0]-patch[1],set(combinations(Y,2))-patch[2]]
sites=set(range(1,7)).union(X,Y)
def keep(w,i,j):return not j or (i not in singles[w] and j not in singles[w] and (i,j) not in holes[w])
