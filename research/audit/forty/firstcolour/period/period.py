from itertools import permutations
for n in range(1,501):
 for order in permutations(range(3)):
  word=[order[i%3] for i in range(n+2)]
  for p in range(3):
   bad=word[0]==word[-1]==p and p not in word[1:-1]
   assert bad==(n==2 and order[0]==p)
print('9000 tests passed')
