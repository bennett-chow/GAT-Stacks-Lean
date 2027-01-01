/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.EndMatching.ChartGram
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.JetAlgebra
import DifferentialGeometry.Geometry.Geodesic.Equation.Koszul

/-! # The Levi-Civita coefficients in the normal-flow Cartesian chart

The inverse Gram and the first derivative of the actual pullback metric determine the
coordinate acceleration of parallel transport. Keeping this formula as a composition
of continuous linear and bilinear maps gives estimates through precisely one less
derivative than the available order of the Gram field.
-/

noncomputable section
open Set Filter Topology Manifold
open scoped ContDiff Manifold RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature

namespace BryantBlueprint
local notation "I₄" => 𝓘(ℝ, Cart)
local notation "L∞" => comap (norm : Cart → ℝ) atTop

/-- The fixed linear map in the Koszul formula at a pair of constant coordinate fields. -/
def koszulPair (v w : Cart) :
    (Cart →L[ℝ] CartesianBilinear) →L[ℝ] CartesianCovector :=
  (ContinuousLinearMap.apply ℝ CartesianCovector w).comp
    ((ContinuousLinearMap.apply ℝ CartesianBilinear v).comp MetricKoszul.koszulCovCLM)

theorem koszulPair_apply (D : Cart →L[ℝ] CartesianBilinear) (v w : Cart) :
    koszulPair v w D = MetricKoszul.koszulCov D v w := MetricKoszul.koszul_cov_clm_apply D v w

/-- The raised Koszul covector in fixed Cartesian slots. -/
def coordinateConnection (G : Cart → CartesianBilinear) (v w : Cart) (x : Cart) : Cart :=
  (G x).inverse (koszulPair v w (fderiv ℝ G x))

theorem coordinateConnection_smooth {G : Cart → CartesianBilinear} {x : Cart}
    (hs : ContDiffAt ℝ ∞ G x) (hi : (G x).IsInvertible) (v w : Cart) :
    ContDiffAt ℝ ∞ (coordinateConnection G v w) x :=
  (hi.contDiffAt_map_inverse.comp x hs).clm_apply
    ((koszulPair v w).contDiff.contDiffAt.comp x (hs.fderiv_right (m := ∞) le_rfl))

/-- Inversion costs no new order in this estimate. The only derivative loss is the
single derivative already present in Koszul's identity. -/
theorem jetBound_coordinateConnection {G : Cart → CartesianBilinear} {n : ℕ}
    (hg : JetBoundAlong id (n + 1) G) (hinv : JetBoundAlong id n (fun x => (G x).inverse))
    (hs : ∀ᶠ x in L∞, ContDiffAt ℝ ∞ G x ∧ (G x).IsInvertible) (v w : Cart) :
    JetBoundAlong id n (coordinateConnection G v w) := by
  let K := koszulPair v w
  have hd : ∀ᶠ x in L∞, ContDiffAt ℝ ∞ (fderiv ℝ G) (id x) :=
    hs.mono fun _ h => h.1.fderiv_right (m := ∞) le_rfl
  have hk := hg.fderiv.clm K hd
  apply hinv.bilinear hk (ContinuousLinearMap.flip (ContinuousLinearMap.apply ℝ Cart))
  filter_upwards [hs, hd] with x hx hdx
  exact ⟨hx.2.contDiffAt_map_inverse.comp x hx.1, K.contDiff.contDiffAt.comp x hdx⟩

namespace NormalEndChart
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Cart M] [IsManifold I₄ ∞ M]
  [T2Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯} (C : NormalEndChart g f)

/-- Scalar coefficients of Ricci in the actual Cartesian transport coordinates. -/
def chartRicci (u v : Cart) (x : Cart) : ℝ :=
  ricciTensor g (C.chart x) (mfderiv I₄ I₄ C.chart x u) (mfderiv I₄ I₄ C.chart x v)

/-- The positive definite Gram is an isomorphism at every point of the actual exterior. -/
theorem gram_invertible {x : Cart} (hx : x ∈ C.chart.source) : (C.gram x).IsInvertible := by
  obtain ⟨h, hh⟩ := C.exists_metric_germ hx
  have hinj : Function.Injective (C.gram x) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    by_contra hne
    have hpos := h.pos x v hne
    have he := congrArg (fun L : CartesianBilinear => L v v) hh.self_of_nhds
    change h.inner x v v = C.gram x v v at he
    simp only [he, hv, zero_apply] at hpos
    exact lt_irrefl _ hpos
  let e := (C.gram x).toLinearMap.linearEquivOfInjective hinj
    (InnerProductSpace.toDual ℝ Cart).toLinearEquiv.finrank_eq
  exact ⟨e.toContinuousLinearEquiv, rfl⟩

/-- Identification with the geometric Levi-Civita derivative of two constant fields,
for every local pullback-metric extension. -/
theorem leviCivita_const_eq_coordinateConnection {x : Cart} (hx : x ∈ C.chart.source)
    (h : SmoothRiemannianMetric I₄ Cart)
    (hh : (fun y => tangentBilinearFormToModel y (h.inner y)) =ᶠ[𝓝 x] C.gram)
    (v w : Cart) : (LeviCivita h) (fun _ : Cart => w) x v = coordinateConnection C.gram v w x := by
  apply ((C.gram_invertible hx).inverse_apply_eq.mpr _).symm
  ext z
  exact (DFunLike.congr_fun (koszulPair_apply (fderiv ℝ C.gram x) v w) z).trans
    (C.koszul_of_germ hx h hh v w z).symm

end NormalEndChart
end BryantBlueprint
