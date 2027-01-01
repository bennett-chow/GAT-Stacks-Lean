/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.TangentGoodSliceRicci

/-! Actual regular-chart maps into the canonical smooth realization of a good
native slice. The inverse metric identification is exactly the native smooth
slice map, so smoothness and the pullback metric law are derived. -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness Bamler Bamler.MetricFlow
open scoped Bundle Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle
variable {I : Set ℝ} (F : MetricFlow.{u} I) (hI : I.OrdConnected) (hIn : I.Nontrivial)
  {t : ℝ} (ht : t ∈ I) (n : ℕ) (z : F.Slice ⟨t, ht⟩)
  (hdim : ∀ x : F.Slice ⟨t, ht⟩, F.HasLocalDimension ⟨⟨t, ht⟩, x⟩ n)
  (hint : F.IsIntrinsicAt ⟨t, ht⟩)

/-- A regular-chart slice map through the actual inverse realization. -/
def goodSliceChartMap (φ : F.RegularChart) (hφt : t ∈ φ.openTimes) :
    φ.Carrier → (goodSliceRealization F hI hIn ht n z hdim hint).model.M :=
  fun a => (goodSliceRealization F hI hIn ht n z hdim hint).identify.symm
    (φ.slice ⟨t,hφt.1⟩ a)

/-- The forward native identification is the actual regular-chart slice map. -/
theorem goodSlice_identify_chart (φ : F.RegularChart) (hφt : t ∈ φ.openTimes)
    (hn : φ.dim = n) (a : φ.Carrier) :
    (goodSliceRealization F hI hIn ht n z hdim hint).identify (φ.toSliceManifold hφt hn a) =
      φ.slice ⟨t,hφt.1⟩ a := rfl

/-- The inverse identification is exactly the pinned smooth slice map. -/
theorem goodSliceChartMap_eq (φ : F.RegularChart) (hφt : t ∈ φ.openTimes)
    (hn : φ.dim = n) :
    goodSliceChartMap F hI hIn ht n z hdim hint φ hφt = φ.toSliceManifold hφt hn := by
  funext a
  apply (goodSliceRealization F hI hIn ht n z hdim hint).identify.injective
  exact (Equiv.apply_symm_apply _ _).trans
    (goodSlice_identify_chart F hI hIn ht n z hdim hint φ hφt hn a).symm

/-- Chart maps into the actual smooth good slice are genuine smooth local
 diffeomorphisms, rather than merely metric inclusions. -/
theorem goodSliceChartMap_localDiffeomorph (φ : F.RegularChart) (hφt : t ∈ φ.openTimes)
    (hn : φ.dim = n) :
    IsLocalDiffeomorph (𝓡 φ.dim) (𝓡 n) ∞
      (goodSliceChartMap F hI hIn ht n z hdim hint φ hφt) := by
  rw [goodSliceChartMap_eq F hI hIn ht n z hdim hint φ hφt hn]
  exact φ.isLocalDiffeomorph_toSliceManifold hφt hn

/-- The exact actual metric pullback identity in chart coefficients. -/
theorem goodSliceChartMap_inner (φ : F.RegularChart) (hφt : t ∈ φ.openTimes)
    (hn : φ.dim = n) (a : φ.Carrier) (v w : TangentSpace (𝓡 φ.dim) a) :
    (goodSliceRealization F hI hIn ht n z hdim hint).model.metric.inner
      (goodSliceChartMap F hI hIn ht n z hdim hint φ hφt a)
      (mfderiv (𝓡 φ.dim) (𝓡 n) (goodSliceChartMap F hI hIn ht n z hdim hint φ hφt) a v)
      (mfderiv (𝓡 φ.dim) (𝓡 n) (goodSliceChartMap F hI hIn ht n z hdim hint φ hφt) a w) =
      (φ.metric t).inner a v w := by
  rw [goodSliceChartMap_eq F hI hIn ht n z hdim hint φ hφt hn]
  exact φ.inner_sliceMetric_toSliceManifold hφt hn a v w

end RicciFlow.VolumeDichotomy
