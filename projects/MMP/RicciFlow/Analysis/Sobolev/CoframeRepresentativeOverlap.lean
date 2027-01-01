/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.CompletedCoframeContraction
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Agreement of continuous coframe representatives of the same completed vector row -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry CovariantDerivative
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.TensorMetric DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology InnerProductSpace NNReal ENNReal BigOperators
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Continuous local fields representing one completed row agree on their open overlap. -/
def coframeRepresentativeOverlapContract (g : SmoothRiemannianMetric I M) {n m : ℕ}
    (ξ : Fin n → C^∞⟮I, M; ℝ⟯) (W : Set M)
    (ψ : Fin m → C^∞⟮I, M; ℝ⟯) (W' : Set M) : Prop :=
  ∀ (B : Fin n → ℝ) (hB : ∀ i, 0 ≤ B i)
    (hb : ∀ i x, Real.sqrt (g.inner x (gradFun g (ξ i) x) (gradFun g (ξ i) x)) ≤ B i)
    (C : Fin m → ℝ) (hC : ∀ i, 0 ≤ C i)
    (hc : ∀ i x, Real.sqrt (g.inner x (gradFun g (ψ i) x) (gradFun g (ψ i) x)) ≤ C i)
    (A A' : Set ℝ), IsOpen A → IsOpen A' →
    ∀ (u : ℝ → TensorL2 1 0 g) (Y Z : ℝ → ∀ x : M, TangentSpace I x),
      ContinuousOn (fun p : ℝ × M => (⟨p.2, Y p.1 p.2⟩ : TangentBundle I M)) (A ×ˢ W) →
      ContinuousOn (fun p : ℝ × M => (⟨p.2, Z p.1 p.2⟩ : TangentBundle I M)) (A' ×ˢ W') →
      (∀ᵐ t ∂volume.restrict A, ∀ᵐ x ∂(riemannianVolumeMeasure I M g).restrict W,
        ∀ i, g.inner x (gradFun g (ξ i) x) (Y t x) =
          vectorL2GradientContraction g (ξ i) (ξ i).contMDiff (B i) (hB i) (hb i) (u t) x) →
      (∀ᵐ t ∂volume.restrict A', ∀ᵐ x ∂(riemannianVolumeMeasure I M g).restrict W',
        ∀ i, g.inner x (gradFun g (ψ i) x) (Z t x) =
          vectorL2GradientContraction g (ψ i) (ψ i).contMDiff (C i) (hC i) (hc i) (u t) x) →
      ∀ t ∈ A ∩ A', ∀ x ∈ W ∩ W', Y t x = Z t x

/-- Compare actual coframe representations on the original metric, measure and vector carrier. -/
def coframeRepresentativeOverlapProducer : Prop :=
  ∀ (g : SmoothRiemannianMetric I M) (n m : ℕ)
    (V : Fin n → compactlySupportedSmoothTangentSections (I := I) (M := M))
    (V' : Fin m → compactlySupportedSmoothTangentSections (I := I) (M := M))
    (ξ : Fin n → C^∞⟮I, M; ℝ⟯) (ψ : Fin m → C^∞⟮I, M; ℝ⟯) (W W' : Set M),
      IsOpen W → IsOpen W' →
      (∀ x ∈ W, ∀ v : TangentSpace I x, v = ∑ j, mvfderiv I (ξ j) x v • (V j).val x) →
      (∀ x ∈ W', ∀ v : TangentSpace I x, v = ∑ j, mvfderiv I (ψ j) x v • (V' j).val x) →
      coframeRepresentativeOverlapContract g ξ W ψ W'

omit [I.Boundaryless] in
private lemma continuous_tangent_eq_of_ae (g : SmoothRiemannianMetric I M)
    (A : Set ℝ) (W : Set M) (hA : IsOpen A) (hW : IsOpen W)
    (Y Z : ℝ → ∀ x : M, TangentSpace I x)
    (hY : ContinuousOn (fun p : ℝ × M =>
      (⟨p.2, Y p.1 p.2⟩ : TangentBundle I M)) (A ×ˢ W))
    (hZ : ContinuousOn (fun p : ℝ × M =>
      (⟨p.2, Z p.1 p.2⟩ : TangentBundle I M)) (A ×ˢ W))
    (he : ∀ᵐ t ∂volume.restrict A,
      ∀ᵐ x ∂(riemannianVolumeMeasure I M g).restrict W, Y t x = Z t x) :
    ∀ t ∈ A, ∀ x ∈ W, Y t x = Z t x := by
  let μ := riemannianVolumeMeasure I M g
  let _ : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  intro t ht x hx
  let e := trivializationAt E (TangentSpace I) x
  let W₀ := W ∩ e.baseSet
  have hW₀ : IsOpen W₀ := hW.inter e.open_baseSet
  have hx₀ : x ∈ W₀ := ⟨hx, mem_baseSet_trivializationAt E (TangentSpace I) x⟩
  let f : ℝ × M → E := fun p => (e ⟨p.2, Y p.1 p.2⟩).2
  let f' : ℝ × M → E := fun p => (e ⟨p.2, Z p.1 p.2⟩).2
  have hf : ContinuousOn f (A ×ˢ W₀) :=
    (e.continuousOn.comp (hY.mono (fun p hp => ⟨hp.1, hp.2.1⟩))
      (fun p hp => e.mem_source.mpr hp.2.2)).snd
  have hf' : ContinuousOn f' (A ×ˢ W₀) :=
    (e.continuousOn.comp (hZ.mono (fun p hp => ⟨hp.1, hp.2.1⟩))
      (fun p hp => e.mem_source.mpr hp.2.2)).snd
  have he₀ : ∀ᵐ s ∂volume.restrict A, ∀ y ∈ W₀, f (s, y) = f' (s, y) := by
    filter_upwards [he, ae_restrict_mem hA.measurableSet] with s hs hsA
    have hs₀ : (fun y => f (s, y)) =ᵐ[μ.restrict W₀] (fun y => f' (s, y)) := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left hs] with y hy
      exact congrArg (fun v : TangentSpace I y => (e ⟨y, v⟩).2) hy
    exact μ.eqOn_open_of_ae_eq hs₀ hW₀
      (hf.comp (continuous_const.prodMk continuous_id).continuousOn (fun y hy => ⟨hsA, hy⟩))
      (hf'.comp (continuous_const.prodMk continuous_id).continuousOn (fun y hy => ⟨hsA, hy⟩))
  have hxEq : (fun s => f (s, x)) =ᵐ[volume.restrict A] (fun s => f' (s, x)) :=
    he₀.mono fun s hs => hs x hx₀
  have hcoord := volume.eqOn_open_of_ae_eq hxEq hA
    (hf.comp (continuous_id.prodMk continuous_const).continuousOn (fun s hs => ⟨hs, hx₀⟩))
    (hf'.comp (continuous_id.prodMk continuous_const).continuousOn (fun s hs => ⟨hs, hx₀⟩)) ht
  have hh := congrArg (e.symm x) hcoord
  simpa only [f, f', e.symm_apply_apply_mk hx₀.2] using hh

/-- Continuous representatives of one native vector row agree across their actual coframes. -/
theorem coframe_representative_overlap (g : SmoothRiemannianMetric I M) (n m : ℕ)
    (V : Fin n → compactlySupportedSmoothTangentSections (I := I) (M := M))
    (V' : Fin m → compactlySupportedSmoothTangentSections (I := I) (M := M))
    (ξ : Fin n → C^∞⟮I, M; ℝ⟯) (ψ : Fin m → C^∞⟮I, M; ℝ⟯) (W W' : Set M)
    (hW : IsOpen W) (hW' : IsOpen W')
    (hspan : ∀ x ∈ W, ∀ v : TangentSpace I x,
      v = ∑ j, mvfderiv I (ξ j) x v • (V j).val x)
    (hspan' : ∀ x ∈ W', ∀ v : TangentSpace I x,
      v = ∑ j, mvfderiv I (ψ j) x v • (V' j).val x) :
    coframeRepresentativeOverlapContract g ξ W ψ W' := by
  classical
  intro B hB hb C hC hc A A' hA hA' u Y Z hY hZ heY heZ
  let μ := riemannianVolumeMeasure I M g
  have hcontract := completed_coframe_contraction g n V ξ W hW hspan
  choose a ha hformula using fun j => hcontract B hB hb (ψ j) (C j) (hC j) (hc j)
  have hpair (j : Fin m) (x : M) (hx : x ∈ W) (v : TangentSpace I x) :
      g.inner x (gradFun g (ψ j) x) v =
        ∑ i, (a j i).val x * g.inner x (gradFun g (ξ i) x) v := by
    have hh := congrArg (g.inner x (gradFun g (ψ j) x)) (hspan x hx v)
    simp only [map_sum, map_smul, smul_eq_mul] at hh
    have hdf (i) : mvfderiv I (ξ i) x v = g.inner x (gradFun g (ξ i) x) v :=
      (inner_gradFun g (ξ i) x v).symm
    simpa only [ha, hdf, mul_comm] using hh
  apply continuous_tangent_eq_of_ae g (A ∩ A') (W ∩ W') (hA.inter hA') (hW.inter hW') Y Z
    (hY.mono (fun p hp => ⟨hp.1.1, hp.2.1⟩))
    (hZ.mono (fun p hp => ⟨hp.1.2, hp.2.2⟩))
  filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left heY,
    ae_restrict_of_ae_restrict_of_subset inter_subset_right heZ] with t htY htZ
  filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left htY,
    ae_restrict_of_ae_restrict_of_subset inter_subset_right htZ,
    ae_restrict_of_ae (ae_all_iff.mpr (fun j => hformula j (u t))),
    ae_restrict_mem (hW.inter hW').measurableSet] with x hxY hxZ hxf hxW
  have hepair (j) : g.inner x (gradFun g (ψ j) x) (Y t x) =
      g.inner x (gradFun g (ψ j) x) (Z t x) := by
    rw [hpair j x hxW.1, hxZ j, hxf j hxW.1]
    exact Finset.sum_congr rfl (fun i _hi => congrArg ((a j i).val x * ·) (hxY i))
  rw [hspan' x hxW.2 (Y t x), hspan' x hxW.2 (Z t x)]
  apply Finset.sum_congr rfl
  intro j _hj
  have hh : mvfderiv I (ψ j) x (Y t x) = mvfderiv I (ψ j) x (Z t x) :=
    (inner_gradFun g (ψ j) x (Y t x)).symm.trans
      ((hepair j).trans (inner_gradFun g (ψ j) x (Z t x)))
  rw [hh]

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end
