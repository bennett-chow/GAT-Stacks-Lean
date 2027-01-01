/-
Copyright (c) 2026 Yuan Liao. All rights reserved.
No license is granted by this file.
Authors: Yuan Liao (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarRelativeTruncation
import RicciFlow.Analysis.Sobolev.ScalarRelativeL2Evolution

/-!
# Sub-Markov structure of the native relative scalar evolution

The actual relative form truncations control the normalized variational
resolvents. A Poisson expansion transfers their bounds to the same bounded
image exponentials, and the existing whole-rate limit transfers them to the
canonical image semigroup. All scalar norms and almost-everywhere properties
use the actual Riemannian volume. No constant-one Lp element is assumed.
-/

noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold ContDiff Topology ENNReal InnerProductSpace RealInnerProductSpace
open scoped BigOperators
private theorem convex_subprobability_sum {X : Type*} [AddCommGroup X] [Module ℝ X]
    {C : Set X} (hc : Convex ℝ C) (h0 : (0 : X) ∈ C)
    {ι : Type*} (s : Finset ι) (w : ι → ℝ) (z : ι → X)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i ≤ 1)
    (hz : ∀ i ∈ s, z i ∈ C) : (∑ i ∈ s, w i • z i) ∈ C := by
  have hs0 : 0 ≤ ∑ i ∈ s, w i := Finset.sum_nonneg hw
  by_cases hs : ∑ i ∈ s, w i = 0
  · have hw0 : ∀ i ∈ s, w i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hw).mp hs
    have hz0 : (∑ i ∈ s, w i • z i) = 0 :=
      Finset.sum_eq_zero (fun i hi => by rw [hw0 i hi, zero_smul])
    rw [hz0]
    exact h0
  · have hcenter := hc.centerMass_mem hw (lt_of_le_of_ne hs0 (Ne.symm hs)) hz
    have hm := hc.smul_mem_of_zero_mem h0 hcenter ⟨hs0, hw1⟩
    simpa only [Finset.centerMass, smul_smul, mul_inv_cancel₀ hs, one_smul] using hm

private theorem poisson_weights_sum (t : ℝ) :
    HasSum (fun n : ℕ => Real.exp (-t) * ((Nat.factorial n : ℝ)⁻¹ * t ^ n)) 1 := by
  have he : HasSum (fun n : ℕ => (Nat.factorial n : ℝ)⁻¹ * t ^ n) (Real.exp t) := by
    simpa only [smul_eq_mul, Real.exp_eq_exp_ℝ] using
      (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) t)
  simpa only [← Real.exp_add, neg_add_cancel, Real.exp_zero] using
    he.mul_left (Real.exp (-t))

private theorem poisson_exponential_invariant {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (S : X →L[ℝ] X) (C : Set X) (hc : Convex ℝ C) (hclosed : IsClosed C)
    (h0 : (0 : X) ∈ C) (hS : ∀ x ∈ C, S x ∈ C)
    (t : ℝ) (ht : 0 ≤ t) (x : X) (hx : x ∈ C) :
    NormedSpace.exp (t • (S - 1)) x ∈ C := by
  let : NormedAlgebra ℚ (X →L[ℝ] X) := .restrictScalars ℚ ℝ _
  let w : ℕ → ℝ := fun n => Real.exp (-t) * ((Nat.factorial n : ℝ)⁻¹ * t ^ n)
  have hw (n : ℕ) : 0 ≤ w n := by dsimp [w]; positivity
  have hwSum : HasSum w 1 := poisson_weights_sum t
  have hpow (n : ℕ) : (S ^ n) x ∈ C := by
    induction n with
    | zero => simpa only [pow_zero, one_apply_eq_self] using hx
    | succ n ih =>
      simpa only [pow_succ', mul_apply_eq_comp] using hS ((S ^ n) x) ih
  have hseries := ((ContinuousLinearMap.apply ℝ X x).hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • S))).const_smul (Real.exp (-t))
  have hsum : HasSum (fun n => w n • (S ^ n) x)
      (Real.exp (-t) • (NormedSpace.exp (t • S)) x) := by
    convert hseries using 1
    · funext n
      change w n • (S ^ n) x = Real.exp (-t) • ((Nat.factorial n : ℝ)⁻¹ • ((t • S) ^ n) x)
      rw [smul_pow, smul_apply, smul_smul, smul_smul]
      simp only [w, mul_assoc]
    · rfl
  have hmem : Real.exp (-t) • (NormedSpace.exp (t • S)) x ∈ C := by
    apply hclosed.mem_of_tendsto hsum.tendsto_sum_nat
    apply Eventually.of_forall
    intro n
    apply convex_subprobability_sum hc h0 (Finset.range n) w (fun i => (S ^ i) x)
    · exact fun i _ => hw i
    · exact hwSum.summable.sum_le_tsum (Finset.range n) (fun i _ => hw i) |>.trans_eq hwSum.tsum_eq
    · exact fun i _ => hpow i
  have hsplit : t • (S - 1) = (-t) • (1 : X →L[ℝ] X) + t • S := by module
  have hcomm : Commute ((-t) • (1 : X →L[ℝ] X)) (t • S) := by
    change (-t) • (1 : X →L[ℝ] X) * (t • S) = (t • S) * ((-t) • 1)
    simpa only [Algebra.algebraMap_eq_smul_one] using Algebra.commutes (-t) (t • S)
  have hexp : NormedSpace.exp ((-t) • (1 : X →L[ℝ] X)) =
      Real.exp (-t) • (1 : X →L[ℝ] X) := by
    simpa only [Algebra.algebraMap_eq_smul_one, Real.exp_eq_exp_ℝ] using
      (NormedSpace.algebraMap_exp_comm (𝕂 := ℝ) (𝔸 := X →L[ℝ] X) (-t)).symm
  simpa only [hsplit, NormedSpace.exp_add_of_commute hcomm, hexp,
    mul_apply_eq_comp, smul_apply, one_apply_eq_self] using hmem

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [I.Boundaryless] in
private theorem positive_part_distance_le (g : SmoothRiemannianMetric I M)
    (a f : Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (hf : ∀ᵐ x ∂riemannianVolumeMeasure I M g, 0 ≤ f x) :
    ‖Lp.posPart a - f‖ ≤ ‖a - f‖ := by
  have hfix : Lp.posPart f = f := by
    apply Lp.ext
    filter_upwards [Lp.lipschitzWith_pos_part.coeFn_compLp (by simp) f, hf] with x hx hpos
    exact hx.trans (max_eq_left hpos)
  calc
    ‖Lp.posPart a - f‖ = ‖Lp.posPart a - Lp.posPart f‖ := by rw [hfix]
    _ ≤ ‖a - f‖ := by
      simpa only [Lp.posPart, NNReal.coe_one, one_mul] using
        Lp.lipschitzWith_pos_part.norm_compLp_sub_le (by simp) a f

private theorem functional_distance (g : SmoothRiemannianMetric I M)
    (r : ℝ) (f : Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (a : TensorH1Compl g 0 0) :
    scalarVariationalFunctional g r (r • f) a =
      scalarMinimalEnergy g a a + r * ‖scalarH1ToL2 g a - f‖ ^ 2 - r * ‖f‖ ^ 2 := by
  simp only [scalarVariationalFunctional, real_inner_smul_left, norm_sub_sq_real]
  rw [real_inner_comm f (scalarH1ToL2 g a)]
  ring

private theorem variational_truncation_comparison (g : SmoothRiemannianMetric I M)
    (D : Set M) (r : ℝ) (hr : 0 < r)
    (f : Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (a b : scalarRelativeFormDomain g D)
    (he : scalarMinimalEnergy g b b ≤ scalarMinimalEnergy g a a)
    (hd : ‖scalarH1ToL2 g b - f‖ ≤ ‖scalarH1ToL2 g a - f‖) :
    scalarVariationalFunctional g r (r • f) b ≤ scalarVariationalFunctional g r (r • f) a := by
  rw [functional_distance, functional_distance]
  have hs : ‖scalarH1ToL2 g b - f‖ ^ 2 ≤ ‖scalarH1ToL2 g a - f‖ ^ 2 :=
    sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.2 hd
  nlinarith [mul_le_mul_of_nonneg_left hs hr.le]

omit [I.Boundaryless] in
private theorem unit_truncation_distance_le (g : SmoothRiemannianMetric I M)
    (a f : Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (hf : ∀ᵐ x ∂riemannianVolumeMeasure I M g, 0 ≤ f x ∧ f x ≤ 1) :
    let κ : ℝ → ℝ := fun t => min (max t 0) 1
    let hκ : LipschitzWith 1 κ := (LipschitzWith.id.max_const 0).min_const 1
    let hκ0 : κ 0 = 0 := by simp only [κ, max_self, min_eq_left zero_le_one]
    ‖hκ.compLp hκ0 a - f‖ ≤ ‖a - f‖ := by
  dsimp only
  let κ : ℝ → ℝ := fun t => min (max t 0) 1
  have hκ : LipschitzWith 1 κ := (LipschitzWith.id.max_const 0).min_const 1
  have hκ0 : κ 0 = 0 := by simp only [κ, max_self, min_eq_left zero_le_one]
  have hfix : hκ.compLp hκ0 f = f := by
    apply Lp.ext
    filter_upwards [hκ.coeFn_compLp hκ0 f, hf] with x hx hb
    exact hx.trans (by simp only [Function.comp_apply, κ, max_eq_left hb.1, min_eq_left hb.2])
  calc
    ‖hκ.compLp hκ0 a - f‖ = ‖hκ.compLp hκ0 a - hκ.compLp hκ0 f‖ := by rw [hfix]
    _ ≤ ‖a - f‖ := by
      simpa only [NNReal.coe_one, one_mul] using hκ.norm_compLp_sub_le hκ0 a f

private theorem normalized_native_resolvent_nonneg (g : SmoothRiemannianMetric I M)
    (D : Set M) (r : ℝ) (hr : 0 < r)
    (f : Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (hf : ∀ᵐ x ∂riemannianVolumeMeasure I M g, 0 ≤ f x) :
    ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      0 ≤ scalarH1ToL2 g (scalarRelativeVariationalSolution g D r hr (r • f)) x := by
  obtain ⟨P, C, _, _, hp, _, _, _, _⟩ := scalarRelativeTruncation g D
  let a := scalarRelativeVariationalSolution g D r hr (r • f)
  rcases hp a with ⟨hPa, _, _, hbounds, _, _, hPE, _⟩
  have hd : ‖scalarH1ToL2 g (P a) - f‖ ≤ ‖scalarH1ToL2 g a - f‖ := by
    change ‖(scalarH1ToL2 g).comp (scalarRelativeFormDomain g D).subtypeL (P a) - f‖ ≤ _
    rw [hPa]
    exact positive_part_distance_le g _ f hf
  have hcmp := variational_truncation_comparison g D r hr f a (P a) hPE hd
  have hmin := scalarRelativeVariationalSolution_minimizes g D r hr (r • f) (P a)
  have hfix : P a = a :=
    (scalarRelativeVariationalFunctional_eq_min_iff g D r hr (r • f) (P a)).mp
      (le_antisymm hcmp hmin)
  rw [hfix] at hbounds
  filter_upwards [hbounds] with x hx
  exact hx.1

private theorem normalized_native_resolvent_unit (g : SmoothRiemannianMetric I M)
    (D : Set M) (r : ℝ) (hr : 0 < r)
    (f : Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (hf : ∀ᵐ x ∂riemannianVolumeMeasure I M g, 0 ≤ f x ∧ f x ≤ 1) :
    ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      0 ≤ scalarH1ToL2 g (scalarRelativeVariationalSolution g D r hr (r • f)) x ∧
      scalarH1ToL2 g (scalarRelativeVariationalSolution g D r hr (r • f)) x ≤ 1 := by
  obtain ⟨P, C, _, _, hp, _, _, _, _⟩ := scalarRelativeTruncation g D
  let a := scalarRelativeVariationalSolution g D r hr (r • f)
  rcases hp a with ⟨_, hCa, _, hbounds, _, _, _, _, hCE, _⟩
  have hd : ‖scalarH1ToL2 g (C a) - f‖ ≤ ‖scalarH1ToL2 g a - f‖ := by
    change ‖(scalarH1ToL2 g).comp (scalarRelativeFormDomain g D).subtypeL (C a) - f‖ ≤ _
    rw [hCa]
    exact unit_truncation_distance_le g _ f hf
  have hcmp := variational_truncation_comparison g D r hr f a (C a) hCE hd
  have hmin := scalarRelativeVariationalSolution_minimizes g D r hr (r • f) (C a)
  have hfix : C a = a :=
    (scalarRelativeVariationalFunctional_eq_min_iff g D r hr (r • f) (C a)).mp
      (le_antisymm hcmp hmin)
  rw [hfix] at hbounds
  filter_upwards [hbounds] with x hx
  exact hx.2


private theorem image_truncation_closed (g : SmoothRiemannianMetric I M) (D : Set M)
    (f : scalarRelativeL2Domain g D) :
    let μ := riemannianVolumeMeasure I M g
    let κ : ℝ → ℝ := fun t => min (max t 0) 1
    let hκ : LipschitzWith 1 κ := (LipschitzWith.id.max_const 0).min_const 1
    let hκ0 : κ 0 = 0 := by simp only [κ, max_self, min_eq_left zero_le_one]
    Lp.posPart (f : Lp ℝ 2 μ) ∈ scalarRelativeL2Domain g D ∧
      hκ.compLp hκ0 (f : Lp ℝ 2 μ) ∈ scalarRelativeL2Domain g D := by
  dsimp only
  let K := scalarRelativeL2Domain g D
  let ι : K →L[ℝ] Lp ℝ 2 (riemannianVolumeMeasure I M g) := K.subtypeL
  let κ : ℝ → ℝ := fun t => min (max t 0) 1
  have hκ : LipschitzWith 1 κ := (LipschitzWith.id.max_const 0).min_const 1
  have hκ0 : κ 0 = 0 := by simp only [κ, max_self, min_eq_left zero_le_one]
  have hclosed : IsClosed (K : Set (Lp ℝ 2 (riemannianVolumeMeasure I M g))) :=
    Submodule.isClosed_topologicalClosure _
  obtain ⟨P, C, _, _, hp, _, _, _, _⟩ := scalarRelativeTruncation g D
  constructor
  · refine (scalarRelativeToL2_denseRange g D).induction_on f
      (hclosed.preimage (Lp.continuous_posPart.comp ι.continuous)) ?_
    intro a
    change Lp.posPart ((scalarH1ToL2 g).comp (scalarRelativeFormDomain g D).subtypeL a) ∈ K
    rw [← (hp a).1]
    exact (scalarRelativeToL2 g D (P a)).property
  · refine (scalarRelativeToL2_denseRange g D).induction_on f
      (hclosed.preimage (hκ.continuous_compLp hκ0 |>.comp ι.continuous)) ?_
    intro a
    change hκ.compLp hκ0 ((scalarH1ToL2 g).comp
      (scalarRelativeFormDomain g D).subtypeL a) ∈ K
    rw [← (hp a).2.1]
    exact (scalarRelativeToL2 g D (C a)).property

omit [I.Boundaryless] in
private theorem isClosed_ae_zero_outside (g : SmoothRiemannianMetric I M) (D : Set M) :
    IsClosed {f : Lp ℝ 2 (riemannianVolumeMeasure I M g) |
      ∀ᵐ x ∂riemannianVolumeMeasure I M g, x ∉ D → f x = 0} := by
  apply IsSeqClosed.isClosed
  intro seq f hs hlim
  obtain ⟨φ, _, hφ⟩ := tendstoInMeasure_of_tendsto_Lp hlim |>.exists_seq_tendsto_ae
  filter_upwards [ae_all_iff.mpr hs, hφ] with x hx hconv
  intro hnot
  have he (n : ℕ) : seq (φ n) x = 0 := hx (φ n) hnot
  exact tendsto_nhds_unique hconv
    (by simpa only [he] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)))

private theorem image_ae_zero_outside (g : SmoothRiemannianMetric I M) (D : Set M)
    (f : scalarRelativeL2Domain g D) :
    ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      x ∉ D → (f : Lp ℝ 2 (riemannianVolumeMeasure I M g)) x = 0 := by
  refine (scalarRelativeToL2_denseRange g D).induction_on f
    ((isClosed_ae_zero_outside g D).preimage (scalarRelativeL2Domain g D).subtypeL.continuous) ?_
  intro a
  obtain ⟨P, C, _, _, hp, _, _, _, _⟩ := scalarRelativeTruncation g D
  rcases hp a with ⟨_, _, _, _, hsupp, _⟩
  filter_upwards [hsupp] with x hx
  exact fun hn => (hx hn).1


private def imageBounds (g : SmoothRiemannianMetric I M) (D : Set M)
    (A : scalarRelativeL2Domain g D →L[ℝ] scalarRelativeL2Domain g D) : Prop :=
  let μ := riemannianVolumeMeasure I M g
  (∀ f : scalarRelativeL2Domain g D, (∀ᵐ x ∂μ, 0 ≤ (f : Lp ℝ 2 μ) x) →
    ∀ᵐ x ∂μ, 0 ≤ (A f : Lp ℝ 2 μ) x) ∧
  (∀ f : scalarRelativeL2Domain g D, (∀ᵐ x ∂μ, 0 ≤ (f : Lp ℝ 2 μ) x ∧ (f : Lp ℝ 2 μ) x ≤ 1) →
    ∀ᵐ x ∂μ, 0 ≤ (A f : Lp ℝ 2 μ) x ∧ (A f : Lp ℝ 2 μ) x ≤ 1)

private theorem image_resolvent_bounds (g : SmoothRiemannianMetric I M) (D : Set M)
    (r : ℝ) (hr : 0 < r) : imageBounds g D (r • scalarRelativeImageResolvent g D r hr) := by
  have hreal (f : scalarRelativeL2Domain g D) :
      ((r • scalarRelativeImageResolvent g D r hr) f :
          Lp ℝ 2 (riemannianVolumeMeasure I M g)) =
        scalarH1ToL2 g (scalarRelativeVariationalSolution g D r hr
          (r • (f : Lp ℝ 2 (riemannianVolumeMeasure I M g)))) := by
    change r • scalarRelativeResolvent g D r hr f = _
    rw [map_smul, Submodule.coe_smul, map_smul]
    rfl
  constructor
  · intro f hf
    rw [hreal]
    exact normalized_native_resolvent_nonneg g D r hr f hf
  · intro f hf
    rw [hreal]
    exact normalized_native_resolvent_unit g D r hr f hf

omit [I.Boundaryless] in
private theorem isClosed_ae_range (g : SmoothRiemannianMetric I M) (s : Set ℝ)
    (hs : IsClosed s) :
    IsClosed {f : Lp ℝ 2 (riemannianVolumeMeasure I M g) |
      ∀ᵐ x ∂riemannianVolumeMeasure I M g, f x ∈ s} := by
  apply IsSeqClosed.isClosed
  intro seq f hseq hlim
  obtain ⟨φ, _, hφ⟩ := tendstoInMeasure_of_tendsto_Lp hlim |>.exists_seq_tendsto_ae
  filter_upwards [ae_all_iff.mpr hseq, hφ] with x hx hconv
  exact hs.mem_of_tendsto hconv (Eventually.of_forall fun n => hx (φ n))

private theorem image_ae_set_geometry (g : SmoothRiemannianMetric I M) (D : Set M)
    (s : Set ℝ) (hs : IsClosed s) (hc : Convex ℝ s) (h0 : 0 ∈ s) :
    let C : Set (scalarRelativeL2Domain g D) :=
      {f | ∀ᵐ x ∂riemannianVolumeMeasure I M g,
        (f : Lp ℝ 2 (riemannianVolumeMeasure I M g)) x ∈ s}
    IsClosed C ∧ Convex ℝ C ∧ (0 : scalarRelativeL2Domain g D) ∈ C := by
  dsimp only
  refine ⟨(isClosed_ae_range g s hs).preimage
    (scalarRelativeL2Domain g D).subtypeL.continuous, ?_, ?_⟩
  · intro f hf h hh a b ha hb hab
    filter_upwards [hf, hh,
      Lp.coeFn_add (a • (f : Lp ℝ 2 (riemannianVolumeMeasure I M g)))
        (b • (h : Lp ℝ 2 (riemannianVolumeMeasure I M g))),
      Lp.coeFn_smul a (f : Lp ℝ 2 (riemannianVolumeMeasure I M g)),
      Lp.coeFn_smul b (h : Lp ℝ 2 (riemannianVolumeMeasure I M g))] with x hfx hhx hadd haf hbh
    change (a • (f : Lp ℝ 2 (riemannianVolumeMeasure I M g)) +
      b • (h : Lp ℝ 2 (riemannianVolumeMeasure I M g))) x ∈ s
    rw [hadd]
    simp only [Pi.add_apply]
    rw [haf, hbh]
    exact hc hfx hhx ha hb hab
  · filter_upwards [Lp.coeFn_zero ℝ 2 (riemannianVolumeMeasure I M g)] with x hx
    change (0 : Lp ℝ 2 (riemannianVolumeMeasure I M g)) x ∈ s
    rw [hx]
    exact h0

private theorem image_bounds_poisson (g : SmoothRiemannianMetric I M) (D : Set M)
    (S : scalarRelativeL2Domain g D →L[ℝ] scalarRelativeL2Domain g D)
    (hb : imageBounds g D S) (t : ℝ) (ht : 0 ≤ t) :
    imageBounds g D (NormedSpace.exp (t • (S - 1))) := by
  have hp := image_ae_set_geometry g D (Ici (0 : ℝ)) isClosed_Ici (convex_Ici 0) (by simp)
  have hu := image_ae_set_geometry g D (Icc (0 : ℝ) 1) isClosed_Icc (convex_Icc 0 1)
    (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩)
  constructor
  · intro f hf
    exact poisson_exponential_invariant S _ hp.2.1 hp.1 hp.2.2
      (fun x hx => hb.1 x hx) t ht f hf
  · intro f hf
    exact poisson_exponential_invariant S _ hu.2.1 hu.1 hu.2.2
      (fun x hx => hb.2 x hx) t ht f hf

private theorem image_bounded_evolution_bounds (g : SmoothRiemannianMetric I M)
    (D : Set M) (r : ℝ) (hr : 0 < r) (t : NNReal) :
    imageBounds g D (scalarRelativeL2BoundedEvolution g D r hr t) := by
  have he : scalarRelativeL2BoundedEvolution g D r hr t =
      NormedSpace.exp (((t : ℝ) * r) • (r • scalarRelativeImageResolvent g D r hr - 1)) := by
    unfold scalarRelativeL2BoundedEvolution
    congr 1
    change (-(t : ℝ)) • (r • (1 - r • scalarRelativeImageResolvent g D r hr)) = _
    module
  rw [he]
  exact image_bounds_poisson g D _ (image_resolvent_bounds g D r hr) _
    (mul_nonneg t.property hr.le)

private theorem image_evolution_bounds (g : SmoothRiemannianMetric I M)
    (D : Set M) (t : NNReal) : imageBounds g D (scalarRelativeL2Evolution g D t) := by
  constructor
  · intro f hf
    have hp := image_ae_set_geometry g D (Ici (0 : ℝ)) isClosed_Ici (convex_Ici 0) (by simp)
    have hlim := (tendstoUniformlyOn_scalarRelativeL2BoundedEvolution g D f t).tendsto_at
      (show t ∈ Iic t by simp)
    exact hp.1.mem_of_tendsto hlim (Eventually.of_forall fun r =>
      (image_bounded_evolution_bounds g D r r.property t).1 f hf)
  · intro f hf
    have hu := image_ae_set_geometry g D (Icc (0 : ℝ) 1) isClosed_Icc (convex_Icc 0 1)
      (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩)
    have hlim := (tendstoUniformlyOn_scalarRelativeL2BoundedEvolution g D f t).tendsto_at
      (show t ∈ Iic t by simp)
    exact hu.1.mem_of_tendsto hlim (Eventually.of_forall fun r =>
      (image_bounded_evolution_bounds g D r r.property t).2 f hf)

private theorem image_order_preserving (g : SmoothRiemannianMetric I M) (D : Set M)
    (A : scalarRelativeL2Domain g D →L[ℝ] scalarRelativeL2Domain g D)
    (hb : imageBounds g D A) (f h : scalarRelativeL2Domain g D)
    (hfh : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      (f : Lp ℝ 2 (riemannianVolumeMeasure I M g)) x ≤
        (h : Lp ℝ 2 (riemannianVolumeMeasure I M g)) x) :
    ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      (A f : Lp ℝ 2 (riemannianVolumeMeasure I M g)) x ≤
        (A h : Lp ℝ 2 (riemannianVolumeMeasure I M g)) x := by
  let μ := riemannianVolumeMeasure I M g
  have hd : ∀ᵐ x ∂μ, 0 ≤ ((h - f : scalarRelativeL2Domain g D) : Lp ℝ 2 μ) x := by
    filter_upwards [hfh, Lp.coeFn_sub (h : Lp ℝ 2 μ) (f : Lp ℝ 2 μ)] with x hx hs
    change 0 ≤ ((h : Lp ℝ 2 μ) - (f : Lp ℝ 2 μ)) x
    rw [hs]
    exact sub_nonneg.mpr hx
  have hout := hb.1 (h - f) hd
  rw [map_sub] at hout
  filter_upwards [hout, Lp.coeFn_sub (A h : Lp ℝ 2 μ) (A f : Lp ℝ 2 μ)] with x hx hs
  change 0 ≤ ((A h : Lp ℝ 2 μ) - (A f : Lp ℝ 2 μ)) x at hx
  rw [hs] at hx
  exact sub_nonneg.mp hx

private theorem image_upper_bound (g : SmoothRiemannianMetric I M) (D : Set M)
    (A : scalarRelativeL2Domain g D →L[ℝ] scalarRelativeL2Domain g D)
    (hb : imageBounds g D A) (B : ℝ) (hB : 0 < B) (f : scalarRelativeL2Domain g D)
    (hf : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      (f : Lp ℝ 2 (riemannianVolumeMeasure I M g)) x ≤ B) :
    ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      (A f : Lp ℝ 2 (riemannianVolumeMeasure I M g)) x ≤ B := by
  let μ := riemannianVolumeMeasure I M g
  let pf : scalarRelativeL2Domain g D := ⟨Lp.posPart (f : Lp ℝ 2 μ),
    (image_truncation_closed g D f).1⟩
  let z : scalarRelativeL2Domain g D := B⁻¹ • pf
  have hz : ∀ᵐ x ∂μ, 0 ≤ (z : Lp ℝ 2 μ) x ∧ (z : Lp ℝ 2 μ) x ≤ 1 := by
    filter_upwards [hf, Lp.coeFn_posPart (f : Lp ℝ 2 μ),
      Lp.coeFn_smul B⁻¹ (pf : Lp ℝ 2 μ)] with x hfx hpf hzx
    change 0 ≤ (B⁻¹ • (pf : Lp ℝ 2 μ)) x ∧ (B⁻¹ • (pf : Lp ℝ 2 μ)) x ≤ 1
    rw [hzx]
    change 0 ≤ B⁻¹ * Lp.posPart (f : Lp ℝ 2 μ) x ∧
      B⁻¹ * Lp.posPart (f : Lp ℝ 2 μ) x ≤ 1
    rw [hpf]
    refine ⟨mul_nonneg (inv_nonneg.mpr hB.le) (le_max_right _ _), ?_⟩
    calc
      B⁻¹ * max ((f : Lp ℝ 2 μ) x) 0 ≤ B⁻¹ * B :=
        mul_le_mul_of_nonneg_left (max_le hfx hB.le) (inv_nonneg.mpr hB.le)
      _ = 1 := inv_mul_cancel₀ hB.ne'
  have hu := hb.2 z hz
  have hAz : A z = B⁻¹ • A pf := map_smul A B⁻¹ pf
  rw [hAz] at hu
  have hApf : ∀ᵐ x ∂μ, (A pf : Lp ℝ 2 μ) x ≤ B := by
    filter_upwards [hu, Lp.coeFn_smul B⁻¹ (A pf : Lp ℝ 2 μ)] with x hx hsm
    change 0 ≤ (B⁻¹ • (A pf : Lp ℝ 2 μ)) x ∧
      (B⁻¹ • (A pf : Lp ℝ 2 μ)) x ≤ 1 at hx
    rw [hsm] at hx
    have hle : B⁻¹ * (A pf : Lp ℝ 2 μ) x ≤ 1 := hx.2
    calc
      (A pf : Lp ℝ 2 μ) x = B * (B⁻¹ * (A pf : Lp ℝ 2 μ) x) := by
        rw [← mul_assoc, mul_inv_cancel₀ hB.ne', one_mul]
      _ ≤ B * 1 := mul_le_mul_of_nonneg_left hle hB.le
      _ = B := mul_one B
  have hcompare := image_order_preserving g D A hb f pf (by
    filter_upwards [Lp.coeFn_posPart (f : Lp ℝ 2 μ)] with x hx
    change (f : Lp ℝ 2 μ) x ≤ Lp.posPart (f : Lp ℝ 2 μ) x
    rw [hx]
    exact le_max_left _ _)
  filter_upwards [hcompare, hApf] with x hx hy
  exact hx.trans hy

private theorem image_absolute_bound (g : SmoothRiemannianMetric I M) (D : Set M)
    (A : scalarRelativeL2Domain g D →L[ℝ] scalarRelativeL2Domain g D)
    (hb : imageBounds g D A) (B : NNReal) (f : scalarRelativeL2Domain g D)
    (hf : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      |(f : Lp ℝ 2 (riemannianVolumeMeasure I M g)) x| ≤ (B : ℝ)) :
    ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      |(A f : Lp ℝ 2 (riemannianVolumeMeasure I M g)) x| ≤ (B : ℝ) := by
  let μ := riemannianVolumeMeasure I M g
  by_cases hB : B = 0
  · subst B
    have hz : f = 0 := by
      apply Subtype.ext
      apply Lp.ext
      filter_upwards [hf, Lp.coeFn_zero ℝ 2 μ] with x hx h0
      exact (abs_eq_zero.mp (le_antisymm hx (abs_nonneg _))).trans h0.symm
    rw [hz, map_zero]
    filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
    change |(0 : Lp ℝ 2 μ) x| ≤ 0
    rw [hx]
    change |(0 : ℝ)| ≤ 0
    norm_num
  · have hBpos : 0 < (B : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hB)
    have hup := image_upper_bound g D A hb B hBpos f
      (hf.mono fun x hx => (le_abs_self _).trans hx)
    have hneg : ∀ᵐ x ∂μ, ((-f : scalarRelativeL2Domain g D) : Lp ℝ 2 μ) x ≤ (B : ℝ) := by
      filter_upwards [hf, Lp.coeFn_neg (f : Lp ℝ 2 μ)] with x hx hn
      change (- (f : Lp ℝ 2 μ)) x ≤ (B : ℝ)
      rw [hn]
      exact (neg_le_abs _).trans hx
    have hlo := image_upper_bound g D A hb B hBpos (-f) hneg
    rw [map_neg] at hlo
    filter_upwards [hup, hlo, Lp.coeFn_neg (A f : Lp ℝ 2 μ)] with x hu hl hn
    change (- (A f : Lp ℝ 2 μ)) x ≤ (B : ℝ) at hl
    rw [hn] at hl
    change -(A f : Lp ℝ 2 μ) x ≤ (B : ℝ) at hl
    exact abs_le.mpr ⟨by linarith, hu⟩

private theorem image_essSup_bound (g : SmoothRiemannianMetric I M) (D : Set M)
    (A : scalarRelativeL2Domain g D →L[ℝ] scalarRelativeL2Domain g D)
    (hb : imageBounds g D A) (f : scalarRelativeL2Domain g D) :
    eLpNorm (A f : Lp ℝ 2 (riemannianVolumeMeasure I M g)) ∞
        (riemannianVolumeMeasure I M g) ≤
      eLpNorm (f : Lp ℝ 2 (riemannianVolumeMeasure I M g)) ∞
        (riemannianVolumeMeasure I M g) := by
  let μ := riemannianVolumeMeasure I M g
  rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable _),
    eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
  by_cases htop : eLpNormEssSup (f : Lp ℝ 2 μ) μ = ⊤
  · rw [htop]
    exact le_top
  · let B : NNReal := (eLpNormEssSup (f : Lp ℝ 2 μ) μ).toNNReal
    have hf : ∀ᵐ x ∂μ, ‖(f : Lp ℝ 2 μ) x‖₊ ≤ B := by
      filter_upwards [ae_le_eLpNormEssSup (f := (f : Lp ℝ 2 μ))] with x hx
      apply ENNReal.coe_le_coe.mp
      change ‖(f : Lp ℝ 2 μ) x‖ₑ ≤ (B : ENNReal)
      simpa only [B, ENNReal.coe_toNNReal htop] using hx
    have hreal : ∀ᵐ x ∂μ, |(f : Lp ℝ 2 μ) x| ≤ (B : ℝ) := by
      filter_upwards [hf] with x hx
      simpa only [← Real.norm_eq_abs, ← coe_nnnorm] using (NNReal.coe_le_coe.mpr hx)
    have hout := image_absolute_bound g D A hb B f hreal
    have hnorm : ∀ᵐ x ∂μ, ‖(A f : Lp ℝ 2 μ) x‖₊ ≤ B := by
      filter_upwards [hout] with x hx
      exact NNReal.coe_le_coe.mp (by simpa only [coe_nnnorm, Real.norm_eq_abs] using hx)
    have hsup := eLpNormEssSup_le_of_ae_nnnorm_bound hnorm
    simpa only [B, ENNReal.coe_toNNReal htop] using hsup

private theorem image_infty_difference (g : SmoothRiemannianMetric I M) (D : Set M)
    (A : scalarRelativeL2Domain g D →L[ℝ] scalarRelativeL2Domain g D)
    (hb : imageBounds g D A) (f h : scalarRelativeL2Domain g D) :
    eLpNorm (fun x => (A f : Lp ℝ 2 (riemannianVolumeMeasure I M g)) x -
        (A h : Lp ℝ 2 (riemannianVolumeMeasure I M g)) x) ∞
        (riemannianVolumeMeasure I M g) ≤
      eLpNorm (fun x => (f : Lp ℝ 2 (riemannianVolumeMeasure I M g)) x -
        (h : Lp ℝ 2 (riemannianVolumeMeasure I M g)) x) ∞
        (riemannianVolumeMeasure I M g) := by
  let μ := riemannianVolumeMeasure I M g
  have hout : (A (f - h) : Lp ℝ 2 μ) = (A f : Lp ℝ 2 μ) - (A h : Lp ℝ 2 μ) := by
    rw [map_sub]
    rfl
  calc
    _ = eLpNorm (A (f - h) : Lp ℝ 2 μ) ∞ μ := by
      rw [hout]
      exact (eLpNorm_congr_ae (Lp.coeFn_sub (A f : Lp ℝ 2 μ) (A h : Lp ℝ 2 μ))).symm
    _ ≤ eLpNorm ((f - h : scalarRelativeL2Domain g D) : Lp ℝ 2 μ) ∞ μ :=
      image_essSup_bound g D A hb (f - h)
    _ = _ := eLpNorm_congr_ae (Lp.coeFn_sub (f : Lp ℝ 2 μ) (h : Lp ℝ 2 μ))

/-- Proposed positivity, sub-Markov and physical infinity contraction of the SAME
relative resolvents, bounded image exponentials and limiting image semigroup. -/
def ScalarRelativeSubMarkovFullProp
    (g : SmoothRiemannianMetric I M) (D : Set M) : Prop :=
  let μ := riemannianVolumeMeasure I M g
  let Q := scalarRelativeFormDomain g D
  let K := scalarRelativeL2Domain g D
  let j : Q →L[ℝ] Lp ℝ 2 μ := (scalarH1ToL2 g).comp Q.subtypeL
  let F : Q →L[ℝ] K := scalarRelativeToL2 g D
  let ι : K →L[ℝ] Lp ℝ 2 μ := K.subtypeL
  let R := scalarRelativeImageResolvent g D
  let V := scalarRelativeL2BoundedEvolution g D
  let Z := scalarRelativeL2Evolution g D
  let κ : ℝ → ℝ := fun t => min (max t 0) 1
  let hκ : LipschitzWith 1 κ := (LipschitzWith.id.max_const 0).min_const 1
  let hκ0 : κ 0 = 0 := by simp only [κ, max_self, min_eq_left zero_le_one]
  let SM : (K →L[ℝ] K) → Prop := fun A =>
    (∀ f : K, (∀ᵐ x ∂μ, 0 ≤ ι f x) → ∀ᵐ x ∂μ, 0 ≤ ι (A f) x) ∧
    (∀ f : K, (∀ᵐ x ∂μ, 0 ≤ ι f x ∧ ι f x ≤ 1) →
      ∀ᵐ x ∂μ, 0 ≤ ι (A f) x ∧ ι (A f) x ≤ 1) ∧
    (∀ f h : K, (∀ᵐ x ∂μ, ι f x ≤ ι h x) →
      ∀ᵐ x ∂μ, ι (A f) x ≤ ι (A h) x) ∧
    (∀ (B : NNReal) (f : K), (∀ᵐ x ∂μ, |ι f x| ≤ (B : ℝ)) →
      ∀ᵐ x ∂μ, |ι (A f) x| ≤ (B : ℝ)) ∧
    (∀ f h : K,
      eLpNorm (fun x => ι (A f) x - ι (A h) x) ∞ μ ≤
        eLpNorm (fun x => ι f x - ι h x) ∞ μ) ∧
    (∀ f : K, ‖ι (A f)‖ ≤ ‖ι f‖)
  (∀ f : K, Lp.posPart (ι f) ∈ K ∧ hκ.compLp hκ0 (ι f) ∈ K) ∧
    (∀ f : K, ∀ᵐ x ∂μ, x ∉ D → ι f x = 0) ∧
    (∀ (r : ℝ) (hr : 0 < r), SM (r • R r hr)) ∧
    (∀ (r : ℝ) (hr : 0 < r) (t : NNReal), SM (V r hr t)) ∧
    (∀ t : NNReal, SM (Z t)) ∧
    Z 0 = ContinuousLinearMap.id ℝ K ∧
    (∀ s t : NNReal, Z (s + t) = (Z s).comp (Z t)) ∧
    (∀ f : K, Continuous (fun t : NNReal => Z t f)) ∧
    (∀ t : NNReal,
      (ι.comp (Z t)).comp F = j.comp (scalarRelativeEvolution g D t))

private theorem image_full_bounds (g : SmoothRiemannianMetric I M) (D : Set M)
    (A : scalarRelativeL2Domain g D →L[ℝ] scalarRelativeL2Domain g D)
    (hb : imageBounds g D A) (hn : ‖A‖ ≤ 1) :
    let μ := riemannianVolumeMeasure I M g
    let K := scalarRelativeL2Domain g D
    let ι : K →L[ℝ] Lp ℝ 2 μ := K.subtypeL
    (∀ f : K, (∀ᵐ x ∂μ, 0 ≤ ι f x) → ∀ᵐ x ∂μ, 0 ≤ ι (A f) x) ∧
    (∀ f : K, (∀ᵐ x ∂μ, 0 ≤ ι f x ∧ ι f x ≤ 1) →
      ∀ᵐ x ∂μ, 0 ≤ ι (A f) x ∧ ι (A f) x ≤ 1) ∧
    (∀ f h : K, (∀ᵐ x ∂μ, ι f x ≤ ι h x) → ∀ᵐ x ∂μ, ι (A f) x ≤ ι (A h) x) ∧
    (∀ (B : NNReal) (f : K), (∀ᵐ x ∂μ, |ι f x| ≤ (B : ℝ)) →
      ∀ᵐ x ∂μ, |ι (A f) x| ≤ (B : ℝ)) ∧
    (∀ f h : K, eLpNorm (fun x => ι (A f) x - ι (A h) x) ∞ μ ≤
      eLpNorm (fun x => ι f x - ι h x) ∞ μ) ∧
    (∀ f : K, ‖ι (A f)‖ ≤ ‖ι f‖) := by
  refine ⟨hb.1, hb.2, image_order_preserving g D A hb,
    image_absolute_bound g D A hb, image_infty_difference g D A hb, ?_⟩
  intro f
  change ‖A f‖ ≤ ‖f‖
  simpa only [one_mul] using A.le_of_opNorm_le hn f

private theorem norm_normalized_image_resolvent_le_one (g : SmoothRiemannianMetric I M)
    (D : Set M) (r : ℝ) (hr : 0 < r) :
    ‖r • scalarRelativeImageResolvent g D r hr‖ ≤ 1 := by
  calc
    ‖r • scalarRelativeImageResolvent g D r hr‖ =
        r * ‖scalarRelativeImageResolvent g D r hr‖ := by
      rw [norm_smul, Real.norm_of_nonneg hr.le]
    _ ≤ r * (1 / r) :=
      mul_le_mul_of_nonneg_left (scalarRelativeImageResolvent_norm_le g D r hr) hr.le
    _ = 1 := by field_simp

/-- The original relative scalar resolvents, bounded exponentials and canonical
limiting semigroup are sub-Markov and contract the physical infinity seminorm. -/
theorem scalarRelativeSubMarkov (g : SmoothRiemannianMetric I M) (D : Set M) :
    ScalarRelativeSubMarkovFullProp g D := by
  dsimp only [ScalarRelativeSubMarkovFullProp]
  refine ⟨image_truncation_closed g D, image_ae_zero_outside g D, ?_, ?_, ?_,
    scalarRelativeL2Evolution_zero g D, scalarRelativeL2Evolution_add g D,
    continuous_scalarRelativeL2Evolution g D, ?_⟩
  · intro r hr
    exact image_full_bounds g D _ (image_resolvent_bounds g D r hr)
      (norm_normalized_image_resolvent_le_one g D r hr)
  · intro r hr t
    exact image_full_bounds g D _ (image_bounded_evolution_bounds g D r hr t)
      (norm_scalarRelativeL2BoundedEvolution_le g D r hr t)
  · intro t
    exact image_full_bounds g D _ (image_evolution_bounds g D t)
      (norm_scalarRelativeL2Evolution_le g D t)
  · intro t
    rw [ContinuousLinearMap.comp_assoc, scalarRelativeL2Evolution_comp]
    rfl

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
