/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeFirstExpansion

/-! # Comparison of normalized variance on proper slabs -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Normalized variance and caloric upper test. All comparisons begin
strictly after the initial clock. -/
def nativeVarianceUpperContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ s b d : ℝ, s < b → b < d → Ioo s d ⊆ D.regular →
    (∀ a ∈ Ioo s b, slabLogLaplacian S a (b - a) ∧
      ∃ K : ℝ, 0 ≤ K ∧ ∀ r ∈ Ioc a b, ∀ x, -K ≤ metricScalarAt (S.family.metric r) x) →
    ∀ u v w, nativeInteriorHeat S s d u → nativeInteriorHeat S s d v →
      nativeInteriorHeat S s d w →
      (∃ B : ℝ, ∀ r ∈ Ioc s b, ∀ x, |v r x| ≤ B) →
      (∃ C : ℝ, ∀ r ∈ Ioc s b, ∀ x, |w r x| ≤ C) →
      (∀ r ∈ Ioc s b, ∀ x,
        2 * (r - s) * normGradSqFun (S.family.metric r) (u r) x ≤ v r x - u r x ^ 2) →
      (∀ ε : ℝ, 0 < ε → ∃ a ∈ Ioo s b, ∀ x,
        (v a x - u a x ^ 2) / (2 * (a - s)) ≤ w a x + ε) →
      ∀ x, (v b x - u b x ^ 2) / (2 * (b - s)) ≤ w b x

open private laplace_scale from RicciFlow.Geometry.Flow.RicciFlow.NativeHeatBarrier
open private scalar_square from RicciFlow.Geometry.Flow.RicciFlow.NativeRowDissipation

local notation "Sc" => C^∞⟮I, M; ℝ⟯
variable {D : RealTimeInterval}

private def normalizedField (u v w : Sc) (c ε : ℝ) : Sc :=
  c • (v + (-1 : ℝ) • (u * u)) + (-1 : ℝ) • w + ContMDiffMap.const (-ε)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] in
private lemma normalized_value (u v w : Sc) (z ε : ℝ) (x : M) :
    normalizedField u v w z⁻¹ ε x = (v x - u x ^ 2) / z - w x - ε := by
  change z⁻¹ * (v x + -1 * (u x * u x)) + -1 * w x + -ε = _
  rw [div_eq_mul_inv]
  ring

private lemma normalized_sign (z u v p q r A : ℝ) (hz : 0 < z)
    (h : z * A ≤ v - u ^ 2) :
    -(2 * 1) / z ^ 2 * (v + -1 * (u * u)) + z⁻¹ * (q + -1 * (p * u + u * p)) + -1 * r ≤
      z⁻¹ * (q + -1 * (2 * u * p + 2 * A)) + -1 * r + 0 := by
  field_simp
  linarith only [h]

omit [T2Space M] [SigmaCompactSpace M] in
private lemma normalized_subsolution (S : SolutionOn (I := I) (M := M) D)
    {s d t : ℝ} {u v w : ℝ → Sc} (hu : nativeInteriorHeat S s d u)
    (hv : nativeInteriorHeat S s d v) (hw : nativeInteriorHeat S s d w)
    (ht : t ∈ Ioo s d) (x : M) (ε : ℝ)
    (h : 2 * (t - s) * normGradSqFun (S.family.metric t) (u t) x ≤ v t x - u t x ^ 2) :
    let V := fun r => normalizedField (u r) (v r) (w r) (2 * (r - s))⁻¹ ε
    deriv (fun r => V r x) t ≤ ΔG (S.family.metric t) (V t) x := by
  intro V
  have hz : 0 < 2 * (t - s) := mul_pos two_pos (sub_pos.mpr ht.1)
  have hi := (((hasDerivAt_id' t).sub_const s).const_mul 2).inv hz.ne'
  have hp := hu.2 t ht x
  have hd := ((hi.mul ((hv.2 t ht x).add ((hp.mul hp).const_mul (-1)))).add
    ((hw.2 t ht x).const_mul (-1))).add_const (-ε)
  unfold V normalizedField
  erw [hd.deriv]
  rw [Δ_g_add, Δ_g_add, laplace_scale, Δ_g_add, laplace_scale, scalar_square,
    laplace_scale, Δ_g_const]
  exact normalized_sign _ _ _ _ _ _ _ hz h

/-- The reverse bound gives the differential sign for comparison.
The trace selects one later starting time for all points. -/
theorem native_variance_upper (S : SolutionOn (I := I) (M := M) D) :
    nativeVarianceUpperContract S := by
  intro hS s b d hsb hbd hr hgeo u v w hu hv hw hvB hwC hrev htrace x
  obtain ⟨B, hB⟩ := hvB
  obtain ⟨C, hC⟩ := hwC
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨a, ha, hstart⟩ := htrace ε he
  obtain ⟨hl, K, hk, hR⟩ := hgeo a ha
  have hi : Icc a b ⊆ Ioo s d := fun _ h => ⟨ha.1.trans_le h.1, h.2.trans_lt hbd⟩
  have hj : Ioc a b ⊆ Ioc s b := fun _ h => ⟨ha.1.trans h.1, h.2⟩
  have hoc := Ioc_subset_Icc_self.trans hi
  let V := fun r => normalizedField (u r) (v r) (w r) (2 * (r - s))⁻¹ ε
  have hz : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => 2 * (p.1 - s)) (Ioo s d ×ˢ (univ : Set M)) :=
    contMDiffOn_const.mul (contMDiff_fst.contMDiffOn.sub contMDiffOn_const)
  have hinv := hz.inv₀ (fun p hp => (mul_pos two_pos (sub_pos.mpr hp.1.1)).ne')
  have hs : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => V p.1 p.2) (Ioo s d ×ˢ (univ : Set M)) :=
    ((hinv.mul (hv.1.add ((contMDiffOn_const (c := (-1 : ℝ))).mul (hu.1.mul hu.1)))).add
      ((contMDiffOn_const (c := (-1 : ℝ))).mul hw.1)).add (contMDiffOn_const (c := -ε))
  have hvx : V b x ≤ 0 := by
    refine native_bounded_comparison S hS a b K (max B 0 / (2 * (a - s)) + C)
      (Ioo s d) ha.2 (hr ⟨ha.1, ha.2.trans hbd⟩) hk isOpen_Ioo hr hoc hl hR V
      (hs.continuousOn.mono (prod_mono hi Subset.rfl)) hs ?_ ?_ ?_ x
    · intro y
      unfold V
      rw [normalized_value]
      linarith only [hstart y]
    · intro r h y
      unfold V
      rw [normalized_value]
      have hp : v r y - u r y ^ 2 ≤ max B 0 :=
        (sub_le_self _ (sq_nonneg _)).trans
          (((le_abs_self _).trans (hB r (hj h) y)).trans (le_max_left _ _))
      have hq := div_le_div₀ (le_max_right B 0) hp (mul_pos two_pos (sub_pos.mpr ha.1))
        (mul_le_mul_of_nonneg_left (sub_le_sub_right h.1.le s) two_pos.le)
      linarith only [hq, (abs_le.mp (hC r (hj h) y)).1, he]
    intro r h y
    exact normalized_subsolution S hu hv hw (hoc h) y ε (hrev r (hj h) y)
  unfold V at hvx
  rw [normalized_value] at hvx
  linarith only [hvx]

end DifferentialGeometry.PDE.RicciFlow
end
