/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscOpenLocal

/-! # Global removal from local distance comparison -/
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

/-- Densely retained points and local bounds arbitrarily close to
isometry give global equality, including at infinite distance. -/
def nativeDiscOpenLengthContract : Prop :=
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℝ, F) ∞ Y]
    [T2Space Y] [SigmaCompactSpace Y] (W : TopologicalSpace.Opens Y),
    Dense (W : Set Y) → ∀ g : SmoothRiemannianMetric 𝓘(ℝ, F) Y,
      (∀ (K : ℝ) (_ : 1 < K) (p : Y),
        ∃ V ∈ 𝓝 p, ∀ x y : W, (x : Y) ∈ V → (y : Y) ∈ V →
          riemannianEDistOf (g.restrictOpen W) x y ≤
            ENNReal.ofReal K * (ENNReal.ofReal K * riemannianEDistOf g x y)) →
      (∀ x y : W, riemannianEDistOf (g.restrictOpen W) x y = riemannianEDistOf g x y) ∧
      ∀ [PreconnectedSpace Y] [PreconnectedSpace W],
        let : LocallyCompactSpace Y := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, F)
        let : LocallyCompactSpace W := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, F)
        let : PseudoMetricSpace W := (g.restrictOpen W).toPseudoMetricSpace
        let Z := UniformSpace.Completion W
        let : PseudoMetricSpace Y := g.toPseudoMetricSpace
        ∃! e : Z ≃ᵢ UniformSpace.Completion Y,
          ∀ x : W, e (x : Z) = (x.val : UniformSpace.Completion Y)

open DifferentialGeometry.Geometry
open UniformSpace

private lemma disc_close_vertices {Y : Type*} [PseudoEMetricSpace Y] {W : Set Y}
    (hd : Dense W) (d : W → W → ℝ≥0∞)
    (htri : ∀ x y z, d x z ≤ d x y + d y z) (C : ℝ≥0∞) (hc : C ≠ ⊤)
    (h : ∀ p : Y, ∃ V ∈ 𝓝 p, ∀ x y : W, x.val ∈ V → y.val ∈ V →
      d x y ≤ C * edist x.val y.val)
    (x y : W) (γ : ℝ → Y) (h0 : γ 0 = x.val) (h1 : γ 1 = y.val)
    (hg : ContinuousOn γ (Icc 0 1)) :
    d x y ≤ C * eVariationOn γ (Icc 0 1) := by
  have hopen (t : Icc (0 : ℝ) 1) : ∃ V : Set Y, IsOpen V ∧ γ t ∈ V ∧
      ∀ z w : W, z.val ∈ V → w.val ∈ V → d z w ≤ C * edist z.val w.val := by
    obtain ⟨U, hu, he⟩ := h (γ t)
    obtain ⟨V, hv, ho, ht⟩ := _root_.mem_nhds_iff.mp hu
    exact ⟨V, ho, ht, fun z w hz hw => he z w (hv hz) (hv hw)⟩
  choose V ho ht he using hopen
  let u := fun t : Icc (0 : ℝ) 1 => γ t
  have hu : Continuous u := hg.domRestrict
  obtain ⟨t, ht0, htm, ⟨n, htn⟩, hcover⟩ :=
    exists_monotone_Icc_subset_open_cover_Icc zero_le_one
      (c := fun i => u ⁻¹' V i) (fun i => hu.isOpen_preimage _ (ho i))
      (fun i _ => mem_iUnion.mpr ⟨i, ht i⟩)
  let p := fun i => u (t i)
  have hp : p 0 = x.val := by simp only [p, u, ht0, h0]
  have hq : p n = y.val := by simp only [p, u, htn n le_rfl, h1]
  let L := fun j => ∑ i ∈ Finset.range j, edist (p (i+1)) (p i)
  have hstep (j : ℕ) : ∃ B ∈ 𝓝 (p j), ∀ z : W, z.val ∈ B →
      d x z ≤ C * (L j + edist (p j) z.val) := by
    induction j with
    | zero =>
      obtain ⟨B, hb, hb'⟩ := h x
      rw [hp]
      exact ⟨B, hb, fun z hz => by simpa [L] using hb' x z (mem_of_mem_nhds hb) hz⟩
    | succ j ih =>
      obtain ⟨B, hb, hB⟩ := ih
      obtain ⟨i, hi⟩ := hcover j
      have hj := htm (Nat.le_succ j)
      have hj₀ : p j ∈ V i := hi (left_mem_Icc.mpr hj)
      have hj₁ : p (j + 1) ∈ V i := hi (right_mem_Icc.mpr hj)
      refine ⟨V i, (ho i).mem_nhds hj₁, ?_⟩
      intro z hz
      have : NeBot (𝓝[W] (p j)) := mem_closure_iff_nhdsWithin_neBot.mp (hd _)
      have hlim : Continuous (fun b : Y =>
          C * ((L j + edist (p j) b) + edist b z.val)) :=
        (ENNReal.continuous_const_mul hc).comp
          ((continuous_const.add (continuous_const.edist continuous_id)).add
            (continuous_id.edist continuous_const))
      have hm : d x z ≤ C * ((L j + edist (p j) (p j)) + edist (p j) z.val) := by
        apply ge_of_tendsto ((hlim.tendsto (p j)).mono_left
          (nhdsWithin_le_nhds (s := W)))
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hb,
          mem_nhdsWithin_of_mem_nhds ((ho i).mem_nhds hj₀)] with b hw hbb hv
        let w : W := ⟨b, hw⟩
        exact (htri x w z).trans ((add_le_add (hB w hbb) (he i w z hv hz)).trans_eq
          (left_distrib C _ _).symm)
      rw [edist_self, add_zero] at hm
      have hl : L (j + 1) = L j + edist (p j) (p (j + 1)) := by
        rw [edist_comm (p j)]
        exact Finset.sum_range_succ _ _
      rw [hl, add_assoc]
      exact hm.trans (mul_le_mul_right (add_le_add le_rfl (edist_triangle _ _ _)) _)
  obtain ⟨B, hb, he'⟩ := hstep n
  rw [hq] at hb he'
  have hy := he' y (mem_of_mem_nhds hb)
  rw [edist_self, add_zero] at hy
  exact hy.trans (mul_le_mul_right (eVariationOn.sum_le (f := γ) (u := fun i => (t i).val)
    (n := n) (fun _ _ hij => htm hij) (fun i => (t i).property)) _)

private lemma disc_dense_completion {U Y : Type*} [PseudoMetricSpace U] [PseudoMetricSpace Y]
    (i : U → Y) (hi : Isometry i) (hd : DenseRange i) :
    ∃! e : Completion U ≃ᵢ Completion Y, ∀ x : U, e x = (i x : Completion Y) := by
  let f := Completion.map i
  have hf : Isometry f := hi.completion_map
  have he (x : U) : f x = (i x : Completion Y) := Completion.map_coe hi.uniformContinuous x
  have hs : Function.Surjective f := by
    have h : DenseRange ((fun y : Y => (y : Completion Y)) ∘ i) :=
      Completion.denseRange_coe.comp hd (Completion.continuous_coe Y)
    intro z
    apply hf.isClosedEmbedding.isClosed_range.closure_eq.subset
    apply closure_mono _ (h z)
    rintro _ ⟨x, rfl⟩
    exact ⟨x, he x⟩
  let e : Completion U ≃ᵢ Completion Y := ⟨Equiv.ofBijective f ⟨hf.injective, hs⟩, hf⟩
  refine ⟨e, he, ?_⟩
  intro e' he'
  apply IsometryEquiv.ext
  intro x
  refine Completion.induction_on x (isClosed_eq e'.continuous e.continuous) ?_
  exact fun y => (he' y).trans (he y).symm

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace in
private lemma disc_length_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y]
    [IsManifold 𝓘(ℝ, F) ∞ Y] [T2Space Y]
    (W : TopologicalSpace.Opens Y) (hd : Dense (W : Set Y))
    (g : SmoothRiemannianMetric 𝓘(ℝ, F) Y)
    (h : ∀ (K : ℝ) (_ : 1 < K) (p : Y),
      ∃ V ∈ 𝓝 p, ∀ x y : W, (x : Y) ∈ V → (y : Y) ∈ V →
        riemannianEDistOf (g.restrictOpen W) x y ≤
          ENNReal.ofReal K * (ENNReal.ofReal K * riemannianEDistOf g x y))
    (x y : W) : riemannianEDistOf (g.restrictOpen W) x y ≤ riemannianEDistOf g x y := by
  let : LocallyCompactSpace Y := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, F)
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, F) : Y → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle F (TangentSpace 𝓘(ℝ, F) : Y → Type _) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  let : PseudoEMetricSpace Y := .ofRiemannianMetric 𝓘(ℝ, F) Y
  by_contra! hlt
  obtain ⟨r, hr, hr'⟩ := exists_between hlt
  have hf : r ≠ ⊤ := ne_top_of_lt hr'
  have hlim : Tendsto (fun k => ENNReal.ofReal k * ENNReal.ofReal k * r)
      (𝓝[>] (1 : ℝ)) (𝓝 r) := by
    have hu := (ENNReal.continuous_ofReal.ennreal_mul ENNReal.continuous_ofReal
      (fun _ => Or.inr ENNReal.ofReal_ne_top) (fun _ => Or.inr ENNReal.ofReal_ne_top))
    have hv := (ENNReal.continuous_mul_const hf).comp hu
    simpa [Function.comp_def] using (hv.continuousWithinAt (x := 1) (s := Ioi 1)).tendsto
  obtain ⟨K, hl, hK⟩ := ((hlim.eventually (gt_mem_nhds hr')).and
    (self_mem_nhdsWithin (a := (1 : ℝ)) (s := Ioi 1))).exists
  let C := ENNReal.ofReal K * ENNReal.ofReal K
  have hc : C ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  change Manifold.riemannianEDist 𝓘(ℝ, F) (x : Y) (y : Y) < r at hr
  obtain ⟨γ, h0, h1, hγ, hlen⟩ := Manifold.exists_lt_of_riemannianEDist_lt hr
  let d := riemannianEDistOf (g.restrictOpen W)
  have htri := riemannianEDistOf_triangle (g.restrictOpen W)
  have hest := disc_close_vertices hd d htri C hc (fun p => by
      obtain ⟨V, hv, he⟩ := h K hK p
      refine ⟨V, hv, fun z w hz hw => ?_⟩
      unfold C
      rw [mul_assoc]
      exact he z w hz hw) x y γ h0 h1 hγ.continuousOn
  have hv : eVariationOn γ (Icc 0 1) ≤ r :=
    (riemannianCurveVariation_le_pathELength g hγ).trans hlen.le
  exact (not_lt_of_ge (hest.trans (mul_le_mul_right hv C))) hl

/-- Approach the subdivision vertices through retained points, without
changing either endpoint. Extend the resulting exact isometry by density. -/
theorem native_disc_open_length : nativeDiscOpenLengthContract := by
  intro F _ _ _ Y _ _ _ _ _ W hd g h
  have he (x y : W) : riemannianEDistOf (g.restrictOpen W) x y = riemannianEDistOf g x y :=
    le_antisymm (disc_length_bound W hd g h x y) (riemannianEDistOf_le_restrictOpen g W x y)
  refine ⟨he, ?_⟩
  intro py pw ly lw mw Z my
  exact @disc_dense_completion W Y mw my Subtype.val (fun x y => (he x y).symm)
    hd.denseRange_val

end DifferentialGeometry.PDE.RicciFlow
end
