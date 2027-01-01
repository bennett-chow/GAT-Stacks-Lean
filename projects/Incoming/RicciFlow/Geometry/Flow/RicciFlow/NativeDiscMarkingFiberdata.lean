/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPivotcover

/-! # The affine pivots of a closed fiber from the resolution projector -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

open DifferentialGeometry.Geometry

/-- The affine column images of the given subset are algebraic. -/
def nativeDiscFiberLoci {Y : Type*} {n : ℕ} (Z : Set Y) (G : Y → Fin n → Fin n → ℂ) : Prop :=
  ∀ i, let A := {y ∈ Z | G y i i ≠ 0}
       let X := (fun y j => G y j i / G y i i) '' A
       X = MvPolynomial.zeroLocus ℂ (MvPolynomial.vanishingIdeal ℂ X)

/-- Use the same normalized degree-one lift, chart germs and resolution
projector on every closed fiber. No continuous global phase is needed. -/
def nativeDiscMarkingFiberdataContract : Prop :=
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    {n : ℕ} (G : Y → Fin n → Fin n → ℂ) (c : Y → OpenPartialHomeomorph Y F) (U : Y → Set F)
    (o : Y → Fin n) (w : Y → F → Fin n → ℂ),
    Continuous G → Function.Injective G →
    (∀ x, x ∈ (c x).source ∧ IsOpen (U x) ∧ U x ⊆ (c x).target ∧ c x x ∈ U x) →
    (∀ x, ∀ z ∈ U x, ContDiffAt ℂ ∞ (w x) z ∧ w x z (o x) = 1 ∧
      G ((c x).symm z) = nativeDiscProjector (w x z)) →
    (∀ x i, G x i i ≠ 0 →
      let u := fun y j => G y j i / G y i i
      ∃ r : (Fin n → ℂ) → F, ContDiffAt ℂ 2 r (u x) ∧ ∀ᶠ y in 𝓝 x, r (u y) = c x y) →
    let V := fun x =>
      let e := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => ℂ)).symm
      let z := e (w x (c x x))
      (‖z‖ : ℂ)⁻¹ • z
    ∀ Z, nativeDiscFiberLoci Z G → nativeDiscFiberPivots Z V c U

/-- Each column on its nonvanishing locus admits a smooth return.
At the center pivot this also gives injectivity of the differential.
The fixed unit lift is a nonzero scalar multiple of the chart tuple. -/
theorem native_disc_marking_fiberdata : nativeDiscMarkingFiberdataContract := by
  intro E _ _ Y _ _ n G c U o w hg hinj hu hd hret V Z hs
  have hc₀ := fun x => (hu x).1
  have hnorm (x) (z) (hz : z ∈ U x) : w x z (o x) = 1 := (hd x z hz).2.1
  have hw (x) (z) (hz : z ∈ U x) : ContDiffAt ℂ ∞ (w x) z := (hd x z hz).1
  have hchart (x) (z) (hz : z ∈ U x) : G ((c x).symm z) = nativeDiscProjector (w x z) :=
    (hd x z hz).2.2
  have hcenter (x) : G x = nativeDiscProjector (w x (c x x)) := by
    simpa only [(c x).left_inv (hc₀ x)] using hchart x _ (hu x).2.2.2
  have h₁ (x) : G x (o x) (o x) ≠ 0 := by
    have h := (hnorm x _ (hu x).2.2.2).trans_ne one_ne_zero
    rw [hcenter x]
    exact ((native_disc_projector _ _ h).2.2.1 _).mpr h
  have hrec (y : Y) (k : Fin n) (hk : G y k k ≠ 0) :
      nativeDiscProjector (fun l => G y l k / G y k k) = G y := by
    have hn := (hnorm y _ (hu y).2.2.2).trans_ne one_ne_zero
    rw [hcenter y] at hk ⊢
    exact (native_disc_marking_column _ k (((native_disc_projector _ (o y) hn).2.2.1 k).mp hk)).1
  let A' := fun l => {y | y ∈ Z ∧ G y l l ≠ 0}
  let u := fun l y j => G y j l / G y l l
  have hinju (l : Fin n) : Set.InjOn (u l) (A' l) := by
    intro x hx y hy he
    exact hinj ((hrec x l hx.2).symm.trans
      ((congrArg nativeDiscProjector he).trans (hrec y l hy.2)))
  refine ⟨A', fun l => u l '' A' l, u, ?_, hs, ?_, ?_, ?_⟩
  · ext y
    rw [Set.mem_iUnion]
    exact ⟨fun hy => ⟨o y, hy, h₁ y⟩, fun ⟨_, h⟩ => h.1⟩
  · intro l
    refine ⟨Set.mapsTo_image _ _, ?_, hinju l⟩
    have hgj (j : Fin n) : Continuous (fun y => G y j l) :=
      (continuous_apply l).comp ((continuous_apply j).comp hg)
    exact continuousOn_pi.mpr fun j =>
      (hgj j).continuousOn.div (hgj l).continuousOn (fun _ hy => hy.2)
  · intro l x hx
    obtain ⟨r, hreg, hleft⟩ := hret x l hx.2
    refine ⟨r, hleft.self_of_nhds, hleft.filter_mono nhdsWithin_le_nhds, hreg, ?_⟩
    exact native_disc_marking_return G hg hinj l (A' l)
      (fun y hy => ⟨hy.2, hrec y l hy.2⟩) (c x) x r hx (hc₀ x) hleft
  have hp (x) (z) (hz : z ∈ U x) (l) :
      (G ((c x).symm z) l l ≠ 0 ↔ w x z l ≠ 0) ∧
        (w x z l ≠ 0 → u l ((c x).symm z) = fun j => w x z j / w x z l) := by
    have he : G ((c x).symm z) = nativeDiscProjector (w x z) := hchart x z hz
    unfold u
    rw [he]
    exact ⟨(native_disc_projector _ _ ((hnorm x z hz).trans_ne one_ne_zero)).2.2.1 l,
      fun h => funext (native_disc_projector _ l h).2.2.2⟩
  intro x
  refine ⟨w x, o x, ?_, ?_, fun z hz => ⟨hw x z hz, hnorm x z hz, fun l =>
    ⟨and_congr_right fun _ => (hp x z hz l).1,
      fun h => (hp x z hz l).2 ((hp x z hz l).1.mp h.2)⟩⟩⟩
  · have hz := (hu x).2.2.2
    have hU := (hu x).2.2.1 hz
    obtain ⟨r, hreg, hleft⟩ := hret x (o x) (h₁ x)
    have he (z) (hz' : z ∈ U x) : u (o x) ((c x).symm z) = w x z := by
      rw [(hp x z hz' _).2 ((hnorm x z hz').trans_ne one_ne_zero)]
      simp [hnorm x z hz']
    have he₀ := he (c x x) hz
    rw [(c x).left_inv (hc₀ x)] at he₀
    change ContDiffAt ℂ 2 r (u (o x) x) at hreg
    rw [he₀] at hreg
    have hl : r ∘ w x =ᶠ[𝓝 (c x x)] id := by
      have hlim := ((c x).continuousAt_symm hU).tendsto
      rw [(c x).left_inv (hc₀ x)] at hlim
      filter_upwards [(hu x).2.1.mem_nhds hz, hlim.eventually hleft] with z hz' hr'
      change r (u (o x) ((c x).symm z)) = _ at hr'
      rw [he z hz', (c x).right_inv ((hu x).2.2.1 hz')] at hr'
      exact hr'
    have heq := hl.fderiv_eq (𝕜 := ℂ)
    rw [fderiv_comp _ (hreg.differentiableAt (by decide))
      ((hw x _ hz).differentiableAt (by simp)), fderiv_id] at heq
    intro a b hab
    have hh := congrArg (fderiv ℂ r (w x (c x x))) hab
    exact (DFunLike.congr_fun heq a).symm.trans (hh.trans (DFunLike.congr_fun heq b))
  let e := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => ℂ)).symm
  let z := e (w x (c x x))
  have hne : z ≠ 0 := by
    intro h
    have h₀ : z (o x) = 1 := hnorm x _ (hu x).2.2.2
    rw [h] at h₀
    exact zero_ne_one h₀
  exact ⟨(‖z‖ : ℂ)⁻¹, inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hne)),
    fun _ => rfl⟩

end DifferentialGeometry.PDE.RicciFlow
end
