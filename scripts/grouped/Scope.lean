import Converse

/-! # Theorem types and geometric hypotheses for F and G -/

open Parafree.Pro.Homology
open Parafree.Pro.Homology.Transport

#check Orr.Diagram.theoremF_i_algebra
#check theoremF_i_reduction
#check theoremF_i_framed

#print CircleLink.HomologyBoundary
#print CircleLink.Sublink
#print CircleLink.Upper
#print CircleLink.Deep
#check CircleLink.normal
#check CircleLink.hbl_group
#check CircleLink.invariant
#check CircleLink.theoremF_i_geometric
#check CircleLink.theoremF_i_converse

#print Framing
#print SphereLink
#print Projects
#print Slicing.Slice
#print Slicing.AllPoints
#print Slicing.Ambient
#check Slicing.Ambient.balls
#check Slicing.theoremF_ii_compact

#print Slicing.Filling
#print Slicing.Filling.BallPair
#print Slicing.Computed
#check Slicing.theoremF_ii_surgery
#check Slicing.Unknot.ProductChart.standard_disk
#check Slicing.Unknot.theoremF_ii_unknot

#check Revised.Vogel.theoremF_iii_aspherical

#print Revised.Ribbon.Properties
#print Revised.Ribbon.Indecomposable
#check Revised.Ribbon.theoremG_i_indecomposable
#check Revised.Ribbon.tangle_indecomposable
#check Orr.Diagram.theoremG_iii_obstruction
