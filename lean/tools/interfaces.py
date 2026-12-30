"""Print a transparent referee statement for each graph-level result.
Use only textual local definitions. The proof is the precise checked result."""
from pathlib import Path
import re
ps=Path("Six/Review")
sources=[(name, (ps/(name+".lean")).read_text()) for name in
 ["Graph","Keys","Rows","Index","Criterion","Subtrees","Gluing","Bridge","Theorems","Change","Tests","WordReview","Minimum","SpinePath","Caterpillar"]]
defs={}
def collect(s):
 for m in re.finditer(r"(?m)^(abbrev|def) ([A-Za-z₀-₉_]+)\b.*(?:\n[ \t].*)*",s):
  yield m[2],m[0]
for name,s in sources:
 for d,src in collect(s):
  if name=="Rows":src=src.replace("def "+d+" ","def "+d+" (k : Type) [CommRing k] ")
  defs[d]=src
want=set("""Raw iso Label size Level Vec space blocksOf cutColumn cuts columnX csf Key key real keyOne fuse grow name singleton triple row delta term supplement rows more kernel countP signedD subSix Coker Poly derivative rules roots binary finLabel degreeOnes scoreOn subtreeTotal readable stats glued pendant armKey wordVector quartic onSpine caterpillar""".split())
assert want<=set(defs),want-set(defs)
head="""module
public import Six

/-!
# Graph statements for independent checking

Every statement below is a self-contained Lean expression. Only proof terms
use the project. The local definitions repeat intentionally, so one statement
can be copied into a separate file with only Mathlib imports.

Raw graphs have vertex type Fin n. Label is their quotient by graph
isomorphism. Changing a representative does not change an observation.
The omitted-root polynomial in a Key uses the actual component size as
its variable index. The cut and differential coordinates use size minus one.
The name of an actual rooted tree carries no additional observations.

The two operations on keys are specified by graph theorems at the start.
A vertex subset of a tree induces a tree exactly when it is connected.
Variables in the generating families range only over names realized by
finite unweighted simple trees. Every coefficient ring below is explicit.
-/

@[expose] public section
noncomputable section
open SimpleGraph Module
open scoped Classical

namespace Referee

"""
notes={
"Raw":"All vertex counts together, without labels in the resulting quotient.",
"blocksOf":"The subset s is deleted. Each retained set has exactly one complement.",
"Key":"Rooted graph names use a rational polynomial independently of the target ring.",
"delta":"Applying delta to a linear observation means precomposing with h.",
"term":"One h in the first slot and two successive applications in the second.",
"derivative":"Index i corresponds to the part i+1. This is a derivation, not a variable substitution.",
"signedD":"The half-weight partition number is zero if the weight is odd.",
"subtreeTotal":"The summation index is a vertex set. Isomorphic sets are counted separately."
}
def refs(s):
 return set(re.findall(r'(?<![.\w])([a-zA-Z_]+)\b',s))&want
def header(s):
 take=[]
 def use(d):
  if d in take:return
  for e in defs:
   if e in refs(defs[d]) and e!=d:use(e)
  take.append(d)
 for d in defs:
  if d in refs(s):use(d)
 out=[]
 for d in take:
  line=defs[d]
  line=re.sub('^(?:abbrev|def) ','let ',line)
  if d in notes:out.append("  -- "+notes[d])
  out.append('  '+line.replace('\n','\n  '))
 return '\n'.join(out)+'\n'
specs=[
("GraphNames","public_key",False,"The rooted name distinguishes exactly the root-preserving isomorphism classes."),
("RootProduct","public_glue",False,"The rooted product identifies two roots and introduces no other adjacency."),
("NewParent","public_pendant",False,"The new root is a new vertex whose only neighbor is the previous root."),
("Presentation","mainPresentation",True,"Theorem 1.1. Arbitrary commutative rings, including the integers."),
("OverFields","fieldPresentation",False,"Field form of Theorem 1.1 for formal cut coordinates."),
("OrdinaryCSF","ordinary",True,"The ordinary countable coloring alphabet over the rationals. Integral zero test included."),
("FreeCokernel","public_image",True,"The cut-image quotient is free on n-1 coordinates over every commutative ring."),
("CutRank","imageRank",False,"The numerical cut rank over integral domains, including every field."),
("Index","public_index",True,"Theorem 1.2. The displayed signed expression is proved nonnegative before use as a dimension."),
("Smith","public_smith",True,"Corollary 4.2. Primitive ambient summand, saturation and the two compatible integral bases."),
("Membership","criterion",True,"Corollary 4.3. Existence of the recursive evaluation and of root choices is included."),
("ProperSubtrees","public_classification",True,"Theorem 1.3. The dimension is that of the statistics. The unrestricted score map is injective."),
("CoefficientChange","public_change",False,"The defect over any commutative ring. The quotient is taken inside the cut kernel."),
("UniformTests","public_probes",True,"One family of binary tests works for every coefficient ring, with arbitrary legal roots."),
("TestMinimum","public_lower",False,"No shorter list of additive binary tests can suffice on the integral cut kernel."),
("WholeTree","public_full",True,"The full-tree endpoint is different from the proper-subtree statement."),
("WordBasis","public_quartic",True,"Theorem 1.4. A single list of length-four corrections works over all rings. True adds a parent, false adds a leaf."),
("RowMinimum","public_minrows",False,"At least d additional integral rows are needed even for containment."),
("CaterpillarSupport","public_support",False,"Each correcting relation has at most eight nonzero terms. Every graph has an induced path carrying all other vertices as leaves.")]
def emit(rec):
 thm,src,outer,note=rec
 raw=next(re.search(r'(?m)^theorem '+src+r'\b.*(?:\n[ \t].*)*',s)[0] for _,s in sources if re.search(r'(?m)^theorem '+src+r'\b',s))
 # Split only at the declaration's own proof delimiter.
 line=raw.split(' := by')[0].split(' :=\n')[0]
 if " :\n" not in line:line=line.replace(") : pendant",") :\n  pendant")
 a,body=line.split(' :\n',1)
 params=a[len('theorem '+src):]
 args=' '.join(re.findall(r'\(([a-zA-Z₁-₉]+) :',params))
 if src=="public_classification":args="n k hk hkn"
 import textwrap
 body=textwrap.indent(textwrap.dedent(body),"  ")
 if not outer:
  params=params.replace("(hn :","(_hn :").replace("(ht :","(_ht :").replace("(h :","(_h :")
  body="  ∀"+params+",\n"+'\n'.join("  "+v for v in body.splitlines())
  params=args=''
 assert ' := by' not in body and '  exact ' not in body
 decl=f"/-- {note} -/\ntheorem {thm}{params} :\n"+header(body)+body+" := by\n  exact Six.Review."+src+(" "+args if args else "")+"\n\n"
 return decl
if __name__=="__main__":
 data = head+''.join(emit(r) for r in specs)+"end Referee\n"
 if Path("VerifyInterface.lean").read_text(encoding="utf8") != data:
  raise ValueError("Mismatch in the inlined referee statements")
 print("PASS generated referee file",len(specs))
