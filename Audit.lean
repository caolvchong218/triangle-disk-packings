import TrianglePacking

/-! Print public statements, definitions and kernel axiom dependencies. -/
open TrianglePacking
set_option pp.funBinderTypes true
set_option pp.piBinderTypes true
#print TrianglePacking.Point
#print TrianglePacking.Tri
#print TrianglePacking.UnitTri
#print TrianglePacking.d2
#print TrianglePacking.bary
#print TrianglePacking.ClosedTri
#print TrianglePacking.PackingAt
#print TrianglePacking.R₃
#print TrianglePacking.R₄
#print TrianglePacking.IsRoot₄
#check threeAt
#check fourAt
#check threeExplicit
#check fourExplicit
#check uniqueThree
#check uniqueFour
#check uniqueOptimal
#check noFourthAtThree
#check root₄_unique
#check upperThree
#check upperFour
#check lowerThree
#check lowerFour
#print axioms threeAt
#print axioms fourAt
#print axioms threeExplicit
#print axioms fourExplicit
#print axioms uniqueThree
#print axioms uniqueFour
#print axioms uniqueOptimal
#print axioms noFourthAtThree
#print axioms optimalThree
#print axioms optimalFour_explicit
#print axioms root₄_unique
