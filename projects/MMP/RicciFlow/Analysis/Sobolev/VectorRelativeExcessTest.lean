/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.VectorRelativeRadialTest
import RicciFlow.Analysis.Sobolev.VectorH1MetricTransport
import RicciFlow.Analysis.Sobolev.ScalarH1MetricTransport
import Mathlib.MeasureTheory.Function.LpOrder

/-! # Native relative positive-excess tests for nested-domain comparison -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.TensorMetric
open DifferentialGeometry.Geometry.VectorField DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Riemannian.Forms
open DifferentialGeometry.Geometry.Riemannian.Forms.Minimal
open scoped Manifold ContDiff Topology InnerProductSpace RealInnerProductSpace NNReal
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private lemma relative_transport_mem (g h : SmoothRiemannianMetric I M) {C K : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) g h C) (hA : VectorConnectionBound g h K)
    (D : Set M) :
    ∀ a ∈ vectorRelativeFormDomain g D,
      vectorH1MetricEquiv g h hb hA a ∈ vectorRelativeFormDomain h D := by
  let F := vectorH1MetricEquiv g h hb hA
  have hle : vectorRelativeFormDomain g D ≤
      (vectorRelativeFormDomain h D).comap F.toLinearMap := by
    apply Submodule.topologicalClosure_minimal _ ?_
      ((Submodule.isClosed_topologicalClosure _).preimage F.continuous)
    apply Submodule.span_le.mpr
    rintro a ⟨X, hX, rfl⟩
    change F (smoothToTensorH1Compl g 1 0 (vectorCoreToTensorH1 g
      (compactlySupportedSmoothTangentSections I M).subtype
      compactlySupportedSmoothTangentSections_support X)) ∈ vectorRelativeFormDomain h D
    rw [show F = vectorH1MetricEquiv g h hb hA from rfl, vectorH1MetricEquiv_tangent]
    apply Submodule.le_topologicalClosure
    exact Submodule.subset_span ⟨X, hX, rfl⟩
  exact fun a ha => hle ha

omit [I.Boundaryless] in
private lemma native_length_nonneg (g : SmoothRiemannianMetric I M)
    (N : TensorL2 1 0 g → Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (hN : LipschitzWith 1 N)
    (hcore : ∀ S : SmoothCcTensor g 1 0,
      N (S : TensorL2 1 0 g) =ᵐ[riemannianVolumeMeasure I M g]
        (fun x => Real.sqrt (g.inner x (reconstructVectorField g S x)
          (reconstructVectorField g S x)))) (u : TensorL2 1 0 g) :
    ∀ᵐ x ∂riemannianVolumeMeasure I M g, 0 ≤ N u x := by
  obtain ⟨N₀, h₀, _⟩ := VectorPhysicalNorm.exists_unique_physical_vector_norm g
  have he : N = N₀ := by
    apply SmoothCcTensor.denseRange_toL2.equalizer hN.continuous h₀.1.continuous
    funext S
    exact Lp.ext ((hcore S).trans (h₀.2.1 S).symm)
  rw [he]
  exact (h₀.2.2.1 u).2

/-- Canonical transport preserves the native closed supported vector test domain. -/
theorem vectorH1MetricEquiv_relative (g h : SmoothRiemannianMetric I M) {C K : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) g h C) (hA : VectorConnectionBound g h K)
    (D : Set M) :
    (vectorH1MetricEquiv g h hb hA : TensorH1Compl g 1 0 → TensorH1Compl h 1 0) ''
      (vectorRelativeFormDomain g D : Set (TensorH1Compl g 1 0)) =
        (vectorRelativeFormDomain h D : Set (TensorH1Compl h 1 0)) := by
  let F := vectorH1MetricEquiv g h hb hA
  ext a
  constructor
  · rintro ⟨b, hb', rfl⟩
    exact relative_transport_mem g h hb hA D b hb'
  · intro ha
    refine ⟨F.symm a, ?_, F.apply_symm_apply a⟩
    have hr := relative_transport_mem h g (metricUniformEquivalentOn_symm hb) hA.symm D a ha
    rw [vectorH1MetricEquiv_symm g h hb hA] at hr
    exact hr


/-- Scalar positive parts commute with the actual physical-metric transport. -/
theorem scalarH1MetricEquiv_posPart (g h : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) g h C) (a : TensorH1Compl g 0 0) :
    scalarH1MetricEquiv g h hb (scalarH1PosPart g a) =
      scalarH1PosPart h (scalarH1MetricEquiv g h hb a) := by
  apply scalarH1ToL2_injective h
  apply Lp.ext
  have hac : (riemannianVolumeMeasure I M h).AbsolutelyContinuous
      (riemannianVolumeMeasure I M g) :=
    Measure.absolutelyContinuous_of_le_smul (volumeMeasure_le g h
      (zero_lt_one.trans_le hb.1) (fun x v => (hb.2 x (mem_univ x) v).2))
  filter_upwards [(scalarH1MetricEquiv_ae g h hb (scalarH1PosPart g a)).2,
    (scalarH1MetricEquiv_ae g h hb a).2, hac.ae_eq (scalarH1PosPart_scalar g a),
    scalarH1PosPart_scalar h (scalarH1MetricEquiv g h hb a)] with x h₁ h₂ h₃ h₄
  rw [h₁, h₃, h₄, h₂]

omit [I.Boundaryless] in
/-- The original physical vector norm satisfies the pointwise triangle bound. -/
theorem physical_vector_norm_sub_le (g : SmoothRiemannianMetric I M)
    (N : TensorL2 1 0 g → Lp ℝ 2 (riemannianVolumeMeasure I M g)) :
    LipschitzWith 1 N →
    (∀ S : SmoothCcTensor g 1 0,
      N (S : TensorL2 1 0 g) =ᵐ[riemannianVolumeMeasure I M g]
        (fun x => Real.sqrt (g.inner x (reconstructVectorField g S x)
          (reconstructVectorField g S x)))) →
    ∀ u v : TensorL2 1 0 g, ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      N (u - v) x ≤ N u x + N v x := by
  intro hN hcore u v
  have hall : ∀ p : TensorL2 1 0 g × TensorL2 1 0 g, N (p.1 - p.2) ≤ N p.1 + N p.2 := by
    intro p
    refine (SmoothCcTensor.denseRange_toL2.prodMap SmoothCcTensor.denseRange_toL2).induction_on
      p (isClosed_le (hN.continuous.comp (continuous_fst.sub continuous_snd))
        ((hN.continuous.comp continuous_fst).add (hN.continuous.comp continuous_snd))) ?_
    rintro ⟨S, T⟩
    apply (Lp.coeFn_le _ _).mp
    have hd : (S : TensorL2 1 0 g) - (T : TensorL2 1 0 g) =
        ((S - T : SmoothCcTensor g 1 0) : TensorL2 1 0 g) :=
      (map_sub (UniformSpace.Completion.toComplL :
        SmoothCcTensor g 1 0 →L[ℝ] TensorL2 1 0 g) S T).symm
    change ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      N ((S : TensorL2 1 0 g) - (T : TensorL2 1 0 g)) x ≤
        (N (S : TensorL2 1 0 g) + N (T : TensorL2 1 0 g)) x
    rw [hd]
    filter_upwards [hcore (S - T), hcore S, hcore T,
      Lp.coeFn_add (N (S : TensorL2 1 0 g)) (N (T : TensorL2 1 0 g))]
      with x hx hs ht hadd
    rw [hx, hadd, Pi.add_apply, hs, ht]
    have hf : reconstructVectorField g (S - T) x =
        reconstructVectorField g S x - reconstructVectorField g T x := by rw [map_sub]; rfl
    have hn (z : TangentSpace I x) : Real.sqrt (g.inner x (-z) (-z)) =
        Real.sqrt (g.inner x z z) := by
      simpa only [neg_one_smul, abs_neg, abs_one, one_mul] using sqrt_inner_smul g x (-1) z
    rw [hf, sub_eq_add_neg, ← hn (reconstructVectorField g T x)]
    exact sqrt_inner_add_le g x _ _
  have hh := (Lp.coeFn_le _ _).mpr (hall (u, v))
  filter_upwards [hh, Lp.coeFn_add (N u) (N v)] with x hx hadd
  simpa only [hadd, Pi.add_apply] using hx


/-- The nested-domain positive error and its radial vector test have zero relative boundary. -/
theorem vectorRelativeFormDomain_excess_test (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M)
    (N : TensorL2 1 0 g → Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (a d : TensorH1Compl g 1 0) (k h l : TensorH1Compl g 0 0)
    (R : TensorH1Compl g 0 0 → TensorH1Compl g 1 0) (A B : ℝ≥0) :
    LipschitzWith 1 N →
    (∀ S : SmoothCcTensor g 1 0,
      N (S : TensorL2 1 0 g) =ᵐ[riemannianVolumeMeasure I M g]
        (fun x => Real.sqrt (g.inner x (reconstructVectorField g S x)
          (reconstructVectorField g S x)))) →
    (∀ b, ‖R b‖ ^ 2 ≤ (A : ℝ) + (B : ℝ) * ‖b‖ ^ 2) →
    (∀ b, (∀ᵐ x ∂riemannianVolumeMeasure I M g,
      0 ≤ scalarH1ToL2 g b x ∧
        scalarH1ToL2 g b x ≤ N (TensorH1ComplToTensorL2 g 1 0 (a - d)) x) →
      N (TensorH1ComplToTensorL2 g 1 0 (R b)) = scalarH1ToL2 g b ∧
      ⟪TensorH1ComplToTensorL2 g 1 0 (a - d), TensorH1ComplToTensorL2 g 1 0 (R b)⟫_ℝ =
        ⟪N (TensorH1ComplToTensorL2 g 1 0 (a - d)), scalarH1ToL2 g b⟫_ℝ) →
    scalarH1ToL2 g l = N (TensorH1ComplToTensorL2 g 1 0 (a - d)) →
    d ∈ vectorRelativeFormDomain g (U : Set M) →
    h ∈ scalarRelativeFormDomain g (U : Set M) →
    (∀ᵐ x ∂riemannianVolumeMeasure I M g,
      0 ≤ scalarH1ToL2 g h x ∧ scalarH1ToL2 g h x ≤ scalarH1ToL2 g k x ∧
        N (TensorH1ComplToTensorL2 g 1 0 a) x ≤ scalarH1ToL2 g k x) →
    let b := scalarH1PosPart g (l - (k - h))
    b ∈ scalarRelativeFormDomain g (U : Set M) ∧
      R b ∈ vectorRelativeFormDomain g (U : Set M) := by
  intro hN hcore hRbound hR hl hd hh hdom b
  obtain ⟨ld, hld, _⟩ := exists_unique_vector_length_relative_h1 g U N hN hcore d hd
  have hval : (fun x => scalarH1ToL2 g b x) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => max (N (TensorH1ComplToTensorL2 g 1 0 (a - d)) x -
        (scalarH1ToL2 g k x - scalarH1ToL2 g h x)) 0) := by
    filter_upwards [scalarH1PosPart_scalar g (l - (k - h)),
      Lp.coeFn_sub (scalarH1ToL2 g l) (scalarH1ToL2 g (k - h)),
      Lp.coeFn_sub (scalarH1ToL2 g k) (scalarH1ToL2 g h)] with x hx hs ht
    change scalarH1ToL2 g b x = _ at hx
    rw [map_sub, hs, Pi.sub_apply, map_sub, ht, Pi.sub_apply, hl] at hx
    exact hx
  have hpos : ∀ᵐ x ∂riemannianVolumeMeasure I M g, 0 ≤ scalarH1ToL2 g b x := by
    filter_upwards [hval] with x hx
    rw [hx]
    exact le_max_right _ _
  have hmajor : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      scalarH1ToL2 g b x ≤ scalarH1ToL2 g (ld + h) x := by
    have ht := physical_vector_norm_sub_le g N hN hcore
      (TensorH1ComplToTensorL2 g 1 0 a) (TensorH1ComplToTensorL2 g 1 0 d)
    rw [← map_sub] at ht
    filter_upwards [hval, hdom, ht,
      native_length_nonneg g N hN hcore (TensorH1ComplToTensorL2 g 1 0 d),
      Lp.coeFn_add (scalarH1ToL2 g ld) (scalarH1ToL2 g h)] with x hx hhx htx hn ha
    rw [hx, map_add, ha, Pi.add_apply, hld.1]
    apply max_le
    · linarith [hhx.2.2]
    · exact add_nonneg hn hhx.1
  have hbr : b ∈ scalarRelativeFormDomain g (U : Set M) :=
    scalarRelativeFormDomain_order_ideal g U b (ld + h) hpos hmajor
      ((scalarRelativeFormDomain g (U : Set M)).add_mem hld.2.1 hh)
  refine ⟨hbr, vectorRelativeFormDomain_radial_test g U N (a - d) R A B
    hN hcore hRbound hR b hbr ?_⟩
  filter_upwards [hval, hdom,
    native_length_nonneg g N hN hcore (TensorH1ComplToTensorL2 g 1 0 (a - d))]
    with x hx hhx hn
  rw [hx]
  exact ⟨le_max_right _ _, max_le (by linarith [hhx.2.1]) hn⟩


end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
