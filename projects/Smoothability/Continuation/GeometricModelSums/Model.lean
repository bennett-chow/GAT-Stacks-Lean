import Continuation.GeometricModelSums.Joining
import Smoothability.Realization.ProjectivePlaneOrientation
import Smoothability.Realization.SphereProduct
import Smoothability.Realization.KummerEvenFamilies

/-! Named oriented summands and a connected sum built on the actual chart-gluing quotient. -/
noncomputable section
open Set Topology DifferentialGeometry.Topology IndexTheory.Donaldson
open scoped Manifold ContDiff
namespace Smoothability.Realization

/-- A closed smooth model with an orientation specified by its original integral class. -/
structure OrientedFourModel where
  carrier : Type
  [topology : TopologicalSpace carrier]
  [hausdorff : T2Space carrier]
  [compact : CompactSpace carrier]
  [atlas : ChartedSpace Model4 carrier]
  [smooth : IsManifold (𝓡 4) ∞ carrier]
  [simplyConnected : SimplyConnectedSpace carrier]
  fundamental : integralSingularHomology 4 carrier
  isFundamental : IsFundamentalClass4 fundamental

attribute [instance] OrientedFourModel.topology OrientedFourModel.hausdorff
  OrientedFourModel.compact OrientedFourModel.atlas OrientedFourModel.smooth
  OrientedFourModel.simplyConnected

namespace OrientedFourModel

/-- The empty connected sum is the actual standard four-sphere. -/
def sphere : OrientedFourModel where
  carrier := Sphere4
  fundamental := (exists_fundamentalClass4 Sphere4).choose
  isFundamental := (exists_fundamentalClass4 Sphere4).choose_spec

/-- The projective plane carries the orientation realizing the given unit line. -/
def projective (ε : ℤ) (hε : IsUnit ε) : OrientedFourModel where
  carrier := ProjectivePlane
  fundamental := (projectivePlane_realizes_integralLine ε hε).choose
  isFundamental := (projectivePlane_realizes_integralLine ε hε).choose_spec.1

/-- The product of the two geometric two-spheres. -/
def product : OrientedFourModel where
  carrier := SphereProduct
  fundamental := (exists_fundamentalClass4 SphereProduct).choose
  isFundamental := (exists_fundamentalClass4 SphereProduct).choose_spec

/-- The Kummer orientation on which the exceptional classes have negative square. -/
def kummer : OrientedFourModel where
  carrier := Kummer.Surface
  fundamental := Kummer.negativeExceptionalFundamentalClass
  isFundamental := Kummer.negativeExceptionalFundamentalClass_isFundamental

def reverse (X : OrientedFourModel) : OrientedFourModel :=
  { X with
    fundamental := -X.fundamental
    isFundamental := isFundamentalClass4_neg _ X.isFundamental }

/-- The gluing coordinates and actual fundamental class of an oriented chart sum. -/
structure Joining (A B : OrientedFourModel) where
  left : C(Model4, A.carrier)
  leftOpen : IsOpenEmbedding left
  right : C(Model4, B.carrier)
  rightOpen : IsOpenEmbedding right
  smooth : IsManifold (𝓡 4) ∞ (ChartConnectedSum left leftOpen right rightOpen)
  fundamental : integralSingularHomology 4 (ChartConnectedSum left leftOpen right rightOpen)
  isFundamental : IsFundamentalClass4 fundamental
  pinches : ChartConnectedSum.HasOrientedPinches left leftOpen right rightOpen
    fundamental A.fundamental B.fundamental

def joining (A B : OrientedFourModel) : Joining A B := by
  apply Classical.choice
  obtain ⟨f, hf, g, hg, hs, u, hu, hp⟩ :=
    ChartConnectedSum.exists_smooth_chart_sum_with_pinches A.fundamental A.isFundamental
      B.fundamental B.isFundamental
  exact ⟨⟨f, hf, g, hg, hs, u, hu, hp⟩⟩

/-- The carrier is the original quotient by the inversion gluing on punctured charts. -/
def sum (A B : OrientedFourModel) : OrientedFourModel where
  carrier := ChartConnectedSum (joining A B).left (joining A B).leftOpen
    (joining A B).right (joining A B).rightOpen
  smooth := (joining A B).smooth
  fundamental := (joining A B).fundamental
  isFundamental := (joining A B).isFundamental

theorem sum_intersection_isometry (A B : OrientedFourModel) :
    Nonempty (@LinearMap.BilinForm.IsometryEquiv ℤ
      (IntegralH2 (sum A B).carrier) (IntegralH2 A.carrier × IntegralH2 B.carrier)
      _ _ _ _ Prod.instModule (intersectionForm (sum A B).fundamental)
      (LinearMap.BilinForm.prod
        (intersectionForm A.fundamental) (intersectionForm B.fundamental))) :=
  (joining A B).pinches.isometry _ _ _ _

end OrientedFourModel
end Smoothability.Realization
