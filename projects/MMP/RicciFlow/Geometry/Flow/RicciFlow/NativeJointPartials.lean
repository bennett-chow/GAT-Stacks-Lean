/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativePhysicalRowProduct
import DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakPartialGraph
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # Joint weak spatial derivatives from slice action -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {n : ℕ}
local notation "Z" => EuclideanSpace ℝ (Fin n)

/-- For a prescribed time path with only slice witnesses and an integrable action,
construct product representatives for the scalar and all its spatial partials. -/
def nativeJointPartialsContract (O : Set Z) : Prop :=
  IsOpen O → IsCompact (closure O) → ∀ d : ℝ, 0 < d →
    let τ := timeMeasure d
    let ν := (volume : Measure Z).restrict O
    let μ := τ.prod ν
    ∀ (u : Lp (Lp ℝ 2 ν) 2 τ) (F : ℝ → Z → ℝ) (L : ℝ → ℝ), Integrable L τ →
      (∀ᵐ t ∂τ, (u t : Z → ℝ) =ᵐ[ν] F t) →
      (∀ᵐ t ∂τ, ∀ i : Fin n, ∃ w : Lp ℝ 2 ν,
        DeGiorgi.HasWeakPartialDeriv i w (F t) O ∧ ‖w‖ ^ 2 ≤ L t) →
      ∃ (U : Lp ℝ 2 μ) (D : Fin n → Lp ℝ 2 μ),
        (∀ᵐ t ∂τ, (fun y => U (t, y)) =ᵐ[ν] F t) ∧
        (∀ᵐ t ∂τ, ∀ i, DeGiorgi.HasWeakPartialDeriv i (fun y => D i (t, y)) (F t) O) ∧
        ∀ i, HasProductWeakDerivative μ (Ioo 0 d ×ˢ O) (D i) U (some i)

private lemma select_closed_graph {X : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] [Nonempty X]
    (J : Set (X × X)) (hc : IsClosed J)
    (hu : ∀ f g h, (f, g) ∈ J → (f, h) ∈ J → g = h) :
    ∃ R : X → X, Measurable R ∧ ∀ f g, (f, g) ∈ J → R f = g := by
  let : PolishSpace J := hc.polishSpace
  let p : J → X := fun x => x.val.1
  let q : J → X := fun x => x.val.2
  have hp : Continuous p := continuous_fst.comp continuous_subtype_val
  have hq : Continuous q := continuous_snd.comp continuous_subtype_val
  have hi : Function.Injective p := by
    rintro ⟨⟨f, g⟩, hg⟩ ⟨⟨f', h⟩, hh⟩ he
    change f = f' at he
    subst f'
    exact Subtype.ext (Prod.ext rfl (hu f g h hg hh))
  obtain ⟨R, hR, hr⟩ := (hp.measurableEmbedding hi).exists_measurable_extend
    hq.measurable (fun _ => inferInstance)
  exact ⟨R, hR, fun f g h => congrFun hr ⟨(f, g), h⟩⟩

private lemma partial_path {O : Set Z} (ho : IsOpen O) {τ : Measure ℝ}
    (u : Lp (Lp ℝ 2 (volume.restrict O)) 2 τ) (F : ℝ → Z → ℝ)
    (L : ℝ → ℝ) (hL : Integrable L τ)
    (hf : ∀ᵐ t ∂τ, (u t : Z → ℝ) =ᵐ[volume.restrict O] F t) (i : Fin n)
    (hw : ∀ᵐ t ∂τ, ∃ w : Lp ℝ 2 (volume.restrict O),
      DeGiorgi.HasWeakPartialDeriv i w (F t) O ∧ ‖w‖ ^ 2 ≤ L t) :
    ∃ v : Lp (Lp ℝ 2 (volume.restrict O)) 2 τ,
      ∀ᵐ t ∂τ, DeGiorgi.HasWeakPartialDeriv i (v t) (F t) O := by
  let X := Lp ℝ 2 (volume.restrict O)
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  let J := {w : X × X | DeGiorgi.HasWeakPartialDeriv i w.2 w.1 O}
  have hc : IsClosed J := Euclidean.isClosed_setOf_hasWeakPartialDeriv i
  have hu : ∀ f g h, (f, g) ∈ J → (f, h) ∈ J → g = h := by
    intro f g h hg hh
    change DeGiorgi.HasWeakPartialDeriv i g f O at hg
    exact Lp.ext (hg.ae_eq ho hh ((Lp.memLp g).locallyIntegrable (by norm_num))
      ((Lp.memLp h).locallyIntegrable (by norm_num)))
  obtain ⟨R, hR, hr⟩ := select_closed_graph J hc hu
  have he : ∀ᵐ t ∂τ, DeGiorgi.HasWeakPartialDeriv i (R (u t)) (F t) O ∧
      ‖R (u t)‖ ^ 2 ≤ L t := by
    filter_upwards [hf, hw] with t ht ⟨w, hd, hb⟩
    rw [hr (u t) w (hd.congr_ae ht.symm EventuallyEq.rfl)]
    exact ⟨hd, hb⟩
  have hm : AEStronglyMeasurable (fun t => R (u t)) τ :=
    (hR.comp_aemeasurable (Lp.aestronglyMeasurable u).aemeasurable).aestronglyMeasurable
  have hv : MemLp (fun t => R (u t)) 2 τ := by
    apply (memLp_two_iff_integrable_sq_norm hm).mpr
    apply hL.mono' (hm.norm.pow 2)
    filter_upwards [he] with t ht
    simpa only [Pi.pow_apply, Real.norm_eq_abs, abs_pow, abs_norm] using ht.2
  refine ⟨hv.toLp _, ?_⟩
  filter_upwards [hv.coeFn_toLp, he] with t ht hh
  rw [ht]
  exact hh.1

open private product_weak_derivative_of_slice from
  RicciFlow.Analysis.Sobolev.ScalarWeakBoundaryJetBootstrap

/-- Uniqueness on the closed graph gives measurable spatial derivatives.
The action bound supplies square integrability before product realization. -/
theorem native_joint_partials (O : Set Z) : nativeJointPartialsContract O := by
  intro ho _ d _ τ ν μ u F L hL hf hw
  have hp (i : Fin n) := partial_path ho u F L hL hf i (hw.mono fun _ h => h i)
  choose v hv using hp
  have hn : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  let U := Lp.uncurry ℝ hn u
  let D := fun i => Lp.uncurry ℝ hn (v i)
  have he : ∀ᵐ t ∂τ, (fun y => U (t, y)) =ᵐ[ν] F t := by
    filter_upwards [Lp.uncurry_coeFn (𝕜 := ℝ) hn u, hf] with t ht hh
    exact ht.trans hh
  have hd : ∀ᵐ t ∂τ, ∀ i, DeGiorgi.HasWeakPartialDeriv i
      (fun y => D i (t, y)) (F t) O := by
    apply ae_all_iff.mpr
    intro i
    filter_upwards [Lp.uncurry_coeFn (𝕜 := ℝ) hn (v i), hv i] with t ht hh
    exact hh.congr_ae EventuallyEq.rfl ht.symm
  refine ⟨U, D, he, hd, fun i => product_weak_derivative_of_slice (U := U) (D := D i) i ?_⟩
  filter_upwards [he, hd] with t ht hh
  exact (hh i).congr_ae ht.symm EventuallyEq.rfl

end DifferentialGeometry.PDE.RicciFlow
end
