import DifferentialGeometry.Analysis.Sobolev.Euclidean.Embedding.Rellich.Vector
import DifferentialGeometry.External.DeGiorgi.SobolevSpace.Witnesses

/-!
# Supported smooth Rellich with actual vector derivatives

The pinned PC/GC finite-family Rellich theorem selects arbitrary weak-gradient
witnesses. We identify these witnesses with the actual smooth first derivatives,
transport the result through an actual finite-dimensional real fiber equivalence,
and extend the limit by zero to the original whole-space L2 carrier. A finite
family has one common subsequence. Complex fibers use their underlying real
space with the same norm. No chart, manifold, elliptic or Dirac estimate is assumed.
-/

set_option maxHeartbeats 1200000

noncomputable section
namespace IndexTheory.Index.SmoothFiberRellich
open MeasureTheory Set Filter
open DifferentialGeometry.Analysis.Sobolev
open scoped ContDiff Topology ENNReal
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

omit [NeZero d] in
/-- The arbitrary weak-gradient witness selected by the pinned Rellich
statement agrees a.e. with the ACTUAL smooth derivative. -/
theorem chosen_weakGrad_ae_actual {Ω : Set E} (hΩ : IsOpen Ω) {f : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hw : DeGiorgi.MemW01p 2 f Ω) (i : Fin d) :
    (fun x => (Classical.choose hw.2).weakGrad x i) =ᵐ[volume.restrict Ω]
      (fun x => fderiv ℝ f x (EuclideanSpace.single i 1)) := by
  have hd : MemLp (fun x => fderiv ℝ f x (EuclideanSpace.single i 1)) 2
      (volume.restrict Ω) :=
    (((hf.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hfc.fderiv_apply ℝ (EuclideanSpace.single i 1))).restrict Ω
  exact ((Classical.choose hw.2).isWeakGrad i).ae_eq hΩ
    (DeGiorgi.HasWeakPartialDeriv.of_contDiff hΩ (hf.of_le (by simp)))
    (((Classical.choose hw.2).weakGrad_component_memLp i).locallyIntegrable (by norm_num))
    (hd.locallyIntegrable (by norm_num))

/-- Finite-family Rellich with actual derivatives and actual supported smooth
functions. There is no chosen-gradient bound among the hypotheses. -/
theorem smooth_rellich_coordinates {ι : Type*} [Finite ι]
    {Ω : Set E} (hΩ : IsOpen Ω) (hΩbdd : Bornology.IsBounded Ω)
    (u : ι → ℕ → E → ℝ)
    (hu : ∀ i n, ContDiff ℝ ∞ (u i n))
    (huc : ∀ i n, HasCompactSupport (u i n))
    (hus : ∀ i n, tsupport (u i n) ⊆ Ω)
    (R : ι → ℝ)
    (hub : ∀ i n, eLpNorm (u i n) 2 (volume.restrict Ω) ≤ ENNReal.ofReal (R i))
    (hdb : ∀ i n, ∑ j : Fin d,
      eLpNorm (fun x => fderiv ℝ (u i n) x (EuclideanSpace.single j 1)) 2
        (volume.restrict Ω) ≤ ENNReal.ofReal (R i)) :
    ∃ (φ : ℕ → ℕ) (v : ι → E → ℝ), StrictMono φ ∧
      (∀ i, MemLp (v i) 2 (volume.restrict Ω)) ∧
      ∀ i, Tendsto (fun n => eLpNorm (fun x => u i (φ n) x - v i x) 2
        (volume.restrict Ω)) atTop (𝓝 0) := by
  let hw (i : ι) (n : ℕ) : DeGiorgi.MemW01p 2 (u i n) Ω :=
    DeGiorgi.memW01p_of_contDiff_hasCompactSupport_subset hΩ (hu i n) (huc i n) (hus i n)
  apply rellich_kondrachov_W01p_seq_coordinates hΩ hΩbdd (by norm_num) (by norm_num)
    u hw R hub
  intro i n
  have heq : (∑ j : Fin d, eLpNorm
      (fun x => (Classical.choose (hw i n).2).weakGrad x j) 2 (volume.restrict Ω)) =
      ∑ j : Fin d, eLpNorm
        (fun x => fderiv ℝ (u i n) x (EuclideanSpace.single j 1)) 2 (volume.restrict Ω) := by
    apply Finset.sum_congr rfl
    intro j _
    exact eLpNorm_congr_ae (chosen_weakGrad_ae_actual hΩ (hu i n) (huc i n) (hw i n) j)
  exact heq.le.trans (hdb i n)


/-- Actual smooth scalar coordinate bounds give convergence in the FULL
Euclidean target L2 norm, by the pinned finite-dimensional vector theorem. -/
theorem smooth_rellich_euclidean {ι : Type*} [Fintype ι]
    {Ω : Set E} (hΩ : IsOpen Ω) (hΩbdd : Bornology.IsBounded Ω)
    (u : ℕ → E → EuclideanSpace ℝ ι)
    (hu : ∀ i n, ContDiff ℝ ∞ (fun x => u n x i))
    (huc : ∀ i n, HasCompactSupport (fun x => u n x i))
    (hus : ∀ i n, tsupport (fun x => u n x i) ⊆ Ω)
    (R : ι → ℝ)
    (hub : ∀ i n, eLpNorm (fun x => u n x i) 2 (volume.restrict Ω) ≤ ENNReal.ofReal (R i))
    (hdb : ∀ i n, ∑ j : Fin d,
      eLpNorm (fun x => fderiv ℝ (fun y => u n y i) x (EuclideanSpace.single j 1)) 2
        (volume.restrict Ω) ≤ ENNReal.ofReal (R i)) :
    ∃ (φ : ℕ → ℕ) (v : E → EuclideanSpace ℝ ι), StrictMono φ ∧
      MemLp v 2 (volume.restrict Ω) ∧
      Tendsto (fun n => eLpNorm (fun x => u (φ n) x - v x) 2
        (volume.restrict Ω)) atTop (𝓝 0) := by
  let hw (i : ι) (n : ℕ) : DeGiorgi.MemW01p 2 (fun x => u n x i) Ω :=
    DeGiorgi.memW01p_of_contDiff_hasCompactSupport_subset hΩ (hu i n) (huc i n) (hus i n)
  apply rellich_kondrachov_W01p_seq_euclidean hΩ hΩbdd (by norm_num) (by norm_num)
    u hw R hub
  intro i n
  have heq : (∑ j : Fin d, eLpNorm
      (fun x => (Classical.choose (hw i n).2).weakGrad x j) 2 (volume.restrict Ω)) =
      ∑ j : Fin d, eLpNorm
        (fun x => fderiv ℝ (fun y => u n y i) x (EuclideanSpace.single j 1)) 2 (volume.restrict Ω) := by
    apply Finset.sum_congr rfl
    intro j _
    exact eLpNorm_congr_ae (chosen_weakGrad_ae_actual hΩ (hu i n) (huc i n) (hw i n) j)
  exact heq.le.trans (hdb i n)


/-- Rellich transported through an actual continuous real fiber equivalence.
Complex finite-dimensional fibers are handled by their underlying real space. -/
theorem smooth_rellich_fiber {F ι : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Fintype ι] (T : F ≃L[ℝ] EuclideanSpace ℝ ι)
    {Ω : Set E} (hΩ : IsOpen Ω) (hΩbdd : Bornology.IsBounded Ω)
    (u : ℕ → E → F)
    (hu : ∀ i n, ContDiff ℝ ∞ (fun x => T (u n x) i))
    (huc : ∀ i n, HasCompactSupport (fun x => T (u n x) i))
    (hus : ∀ i n, tsupport (fun x => T (u n x) i) ⊆ Ω)
    (R : ι → ℝ)
    (hub : ∀ i n, eLpNorm (fun x => T (u n x) i) 2 (volume.restrict Ω) ≤ ENNReal.ofReal (R i))
    (hdb : ∀ i n, ∑ j : Fin d,
      eLpNorm (fun x => fderiv ℝ (fun y => T (u n y) i) x (EuclideanSpace.single j 1)) 2
        (volume.restrict Ω) ≤ ENNReal.ofReal (R i))
    (huL2 : ∀ n, MemLp (u n) 2 (volume.restrict Ω)) :
    ∃ (φ : ℕ → ℕ) (v : E → F), StrictMono φ ∧
      MemLp v 2 (volume.restrict Ω) ∧
      Tendsto (fun n => eLpNorm (fun x => u (φ n) x - v x) 2
        (volume.restrict Ω)) atTop (𝓝 0) := by
  obtain ⟨φ, w, hφ, hw, ht⟩ := smooth_rellich_euclidean hΩ hΩbdd
    (fun n x => T (u n x)) hu huc hus R hub hdb
  let L : EuclideanSpace ℝ ι →L[ℝ] F := T.symm.toContinuousLinearMap
  let v : E → F := fun x => L (w x)
  have hv : MemLp v 2 (volume.restrict Ω) := L.comp_memLp' hw
  refine ⟨φ, v, hφ, hv, ?_⟩
  have hb (n : ℕ) : eLpNorm (fun x => u (φ n) x - v x) 2 (volume.restrict Ω) ≤
      ENNReal.ofReal ‖L‖ * eLpNorm (fun x => T (u (φ n) x) - w x) 2
        (volume.restrict Ω) := by
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul ((huL2 (φ n)).sub hv).aestronglyMeasurable
    filter_upwards [] with x
    have hh := L.le_opNorm (T (u (φ n) x) - w x)
    simpa only [map_sub, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply,
      L, v, Pi.sub_apply] using hh
  have hlim := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal ‖L‖) ht (Or.inr (by simp))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hlim) (fun _ => bot_le) hb


/-- Bounded actual derivatives suffice; no preferred weak witness or new
norm on the fiber is imposed. -/
theorem smooth_rellich_norm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F]
    {Ω : Set E} (hΩ : IsOpen Ω) (hΩbdd : Bornology.IsBounded Ω)
    (u : ℕ → E → F) (hu : ∀ n, ContDiff ℝ ∞ (u n))
    (huc : ∀ n, HasCompactSupport (u n)) (hus : ∀ n, tsupport (u n) ⊆ Ω)
    (R : ℝ)
    (hub : ∀ n, eLpNorm (u n) 2 (volume.restrict Ω) ≤ ENNReal.ofReal R)
    (hdb : ∀ n, ∑ j : Fin d,
      eLpNorm (fun x => fderiv ℝ (u n) x (EuclideanSpace.single j 1)) 2
        (volume.restrict Ω) ≤ ENNReal.ofReal R) :
    ∃ (φ : ℕ → ℕ) (v : E → F), StrictMono φ ∧
      MemLp v 2 (volume.restrict Ω) ∧
      Tendsto (fun n => eLpNorm (fun x => u (φ n) x - v x) 2
        (volume.restrict Ω)) atTop (𝓝 0) := by
  let B := Module.finBasis ℝ F
  let T : F ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ F)) :=
    B.equivFunL.trans (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (Module.finrank ℝ F) => ℝ)).symm
  let L (i : Fin (Module.finrank ℝ F)) : F →L[ℝ] ℝ :=
    (PiLp.proj 2 (fun _ : Fin (Module.finrank ℝ F) => ℝ) i).comp T.toContinuousLinearMap
  have hc (n : ℕ) : MemLp (u n) 2 (volume.restrict Ω) :=
    ((hu n).continuous.memLp_of_hasCompactSupport (huc n)).restrict Ω
  have hd (i) (n) (x : E) :
      fderiv ℝ (fun y => T (u n y) i) x = (L i).comp (fderiv ℝ (u n) x) :=
    ((L i).hasFDerivAt.comp x ((hu n).differentiable (by simp)).differentiableAt.hasFDerivAt).fderiv
  apply smooth_rellich_fiber T hΩ hΩbdd u
    (fun i n => (L i).contDiff.comp (hu n))
    (fun i n => (huc n).comp_left (L i).map_zero)
    (fun i n => (tsupport_comp_subset (L i).map_zero (u n)).trans (hus n))
    (fun i => ‖L i‖ * R) _ _ hc
  · intro i n
    calc
      eLpNorm (fun x => T (u n x) i) 2 (volume.restrict Ω)
          ≤ ENNReal.ofReal ‖L i‖ * eLpNorm (u n) 2 (volume.restrict Ω) := by
        apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul
          ((L i).comp_memLp' (hc n)).aestronglyMeasurable
        exact Eventually.of_forall (fun x => (L i).le_opNorm (u n x))
      _ ≤ ENNReal.ofReal ‖L i‖ * ENNReal.ofReal R := mul_le_mul_right (hub n) _
      _ = ENNReal.ofReal (‖L i‖ * R) := (ENNReal.ofReal_mul (norm_nonneg _)).symm
  · intro i n
    calc
      (∑ j : Fin d, eLpNorm (fun x => fderiv ℝ (fun y => T (u n y) i) x
        (EuclideanSpace.single j 1)) 2 (volume.restrict Ω))
          ≤ ∑ j : Fin d, ENNReal.ofReal ‖L i‖ * eLpNorm
            (fun x => fderiv ℝ (u n) x (EuclideanSpace.single j 1)) 2 (volume.restrict Ω) := by
        apply Finset.sum_le_sum
        intro j _
        simp only [hd, ContinuousLinearMap.comp_apply]
        apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul
          ((L i).continuous.comp (((hu n).continuous_fderiv (by simp)).clm_apply
            continuous_const)).aestronglyMeasurable
        exact Eventually.of_forall (fun x => (L i).le_opNorm _)
      _ = ENNReal.ofReal ‖L i‖ * ∑ j : Fin d, eLpNorm
            (fun x => fderiv ℝ (u n) x (EuclideanSpace.single j 1)) 2 (volume.restrict Ω) :=
        (Finset.mul_sum _ _ _).symm
      _ ≤ ENNReal.ofReal ‖L i‖ * ENNReal.ofReal R := mul_le_mul_right (hdb n) _
      _ = ENNReal.ofReal (‖L i‖ * R) := (ENNReal.ofReal_mul (norm_nonneg _)).symm


/-- Actual whole-space L2 compactness for smooth functions with support in
one fixed bounded open set. The limit is zero-extended, not presumed supported. -/
theorem smooth_rellich_Lp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F]
    {Ω : Set E} (hΩ : IsOpen Ω) (hΩbdd : Bornology.IsBounded Ω)
    (u : ℕ → E → F) (hu : ∀ n, ContDiff ℝ ∞ (u n))
    (huc : ∀ n, HasCompactSupport (u n)) (hus : ∀ n, tsupport (u n) ⊆ Ω)
    (R : ℝ) (hub : ∀ n, eLpNorm (u n) 2 volume ≤ ENNReal.ofReal R)
    (hdb : ∀ n, ∑ j : Fin d,
      eLpNorm (fun x => fderiv ℝ (u n) x (EuclideanSpace.single j 1)) 2 volume
        ≤ ENNReal.ofReal R) :
    ∃ (φ : ℕ → ℕ) (v : Lp F 2 (volume : Measure E)), StrictMono φ ∧
      Tendsto (fun n => ((hu (φ n)).continuous.memLp_of_hasCompactSupport (huc (φ n))).toLp
        (u (φ n))) atTop (𝓝 v) := by
  obtain ⟨φ, w, hφ, hw, ht⟩ := smooth_rellich_norm hΩ hΩbdd u hu huc hus R
    (fun n => (eLpNorm_restrict_le (u n) 2 volume Ω).trans (hub n))
    (fun n => (Finset.sum_le_sum (fun j _ =>
      eLpNorm_restrict_le (fun x => fderiv ℝ (u n) x (EuclideanSpace.single j 1)) 2 volume Ω)).trans (hdb n))
  have hv : MemLp (Ω.indicator w) 2 volume := (memLp_indicator_iff_restrict hΩ.measurableSet).mpr hw
  refine ⟨φ, hv.toLp _, hφ, ?_⟩
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _
    (fun n => (hu (φ n)).continuous.memLp_of_hasCompactSupport (huc (φ n))) _ hv).mpr
  have he (n : ℕ) : (fun x => u (φ n) x - Ω.indicator w x) =
      Ω.indicator (fun x => u (φ n) x - w x) := by
    ext x
    by_cases hx : x ∈ Ω
    · simp [hx]
    · have hz : u (φ n) x = 0 := by
        by_contra hn
        exact hx (hus (φ n) (subset_tsupport _ hn))
      simp [hx, hz]
  change Tendsto (fun n => eLpNorm (fun x => u (φ n) x - Ω.indicator w x) 2 volume) atTop (𝓝 0)
  simpa only [he, eLpNorm_indicator_eq_eLpNorm_restrict hΩ.measurableSet] using ht

private theorem smooth_rellich_Lp_finset {F J : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (s : Finset J)
    {Ω : Set E} (hΩ : IsOpen Ω) (hΩbdd : Bornology.IsBounded Ω)
    (u : J → ℕ → E → F) (hu : ∀ j n, ContDiff ℝ ∞ (u j n))
    (huc : ∀ j n, HasCompactSupport (u j n)) (hus : ∀ j n, tsupport (u j n) ⊆ Ω)
    (R : J → ℝ) (hub : ∀ j n, eLpNorm (u j n) 2 volume ≤ ENNReal.ofReal (R j))
    (hdb : ∀ k n, ∑ j : Fin d,
      eLpNorm (fun x => fderiv ℝ (u k n) x (EuclideanSpace.single j 1)) 2 volume
        ≤ ENNReal.ofReal (R k)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ j ∈ s,
      ∃ v : Lp F 2 (volume : Measure E),
        Tendsto (fun n => ((hu j (φ n)).continuous.memLp_of_hasCompactSupport (huc j (φ n))).toLp
          (u j (φ n))) atTop (𝓝 v) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨id, strictMono_id, by simp⟩
  | @insert j s hj ih =>
    obtain ⟨φ, hφ, ht⟩ := ih
    obtain ⟨ψ, v, hψ, hv⟩ := smooth_rellich_Lp hΩ hΩbdd (fun n => u j (φ n))
      (fun n => hu j (φ n)) (fun n => huc j (φ n)) (fun n => hus j (φ n))
      (R j) (fun n => hub j (φ n)) (fun n => hdb j (φ n))
    refine ⟨φ ∘ ψ, hφ.comp hψ, ?_⟩
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact ⟨v, hv⟩
    · obtain ⟨w, hw⟩ := ht k hk
      exact ⟨w, hw.comp hψ.tendsto_atTop⟩

/-- One common subsequence in the ORIGINAL F-valued whole-space L2 carriers
for every member of a finite smooth cutoff family. -/
theorem smooth_rellich_Lp_finite {F J : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [Fintype J]
    {Ω : Set E} (hΩ : IsOpen Ω) (hΩbdd : Bornology.IsBounded Ω)
    (u : J → ℕ → E → F) (hu : ∀ j n, ContDiff ℝ ∞ (u j n))
    (huc : ∀ j n, HasCompactSupport (u j n)) (hus : ∀ j n, tsupport (u j n) ⊆ Ω)
    (R : J → ℝ) (hub : ∀ j n, eLpNorm (u j n) 2 volume ≤ ENNReal.ofReal (R j))
    (hdb : ∀ k n, ∑ j : Fin d,
      eLpNorm (fun x => fderiv ℝ (u k n) x (EuclideanSpace.single j 1)) 2 volume
        ≤ ENNReal.ofReal (R k)) :
    ∃ (φ : ℕ → ℕ) (v : J → Lp F 2 (volume : Measure E)), StrictMono φ ∧
      ∀ j, Tendsto (fun n => ((hu j (φ n)).continuous.memLp_of_hasCompactSupport (huc j (φ n))).toLp
        (u j (φ n))) atTop (𝓝 (v j)) := by
  classical
  obtain ⟨φ, hφ, ht⟩ := smooth_rellich_Lp_finset Finset.univ hΩ hΩbdd u hu huc hus R hub hdb
  choose v hv using fun j => ht j (Finset.mem_univ j)
  exact ⟨φ, v, hφ, hv⟩

end IndexTheory.Index.SmoothFiberRellich
