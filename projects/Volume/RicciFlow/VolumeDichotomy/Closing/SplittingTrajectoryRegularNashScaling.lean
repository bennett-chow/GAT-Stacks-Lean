/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Analysis.Calculus.Compactness.EventualSmoothPostcomposition
import DifferentialGeometry.Analysis.Calculus.MapConvergence.Parameter

/-! # Actual parabolic coordinate coefficient scaling

The physical clock is `T-r²σ` and the coordinate is `r x`. Coefficients
need be smooth only near the actual retained pole. Every fixed compact
rescaled cylinder eventually lies there. Principal, drift and potential
coefficients correspond to weights zero, one and two.
-/
noncomputable section
open Set Filter
open RicciFlow.Analysis.Calculus.Compactness
open DifferentialGeometry.CheegerGromovCompactness
open scoped Topology ContDiff
namespace RicciFlow.VolumeDichotomy.Closing
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- All actual parabolic coefficient jets converge under physical coordinate
blow-up, despite the original coefficient being smooth only locally. -/
theorem regular_coordinate_scaled_coefficient_converges
    {V : Set (ℝ × E)} (hV : IsOpen V) (T : ℝ) (hT : (T, (0 : E)) ∈ V)
    (f : ℝ × E → F) (hf : ContDiffOn ℝ ∞ f V)
    (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0)) (k : ℕ) :
    MapCInfConvergenceOnCompacts (univ : Set (ℝ × E))
      (fun n q => (r n) ^ k • f (T - (r n) ^ 2 * q.1, (r n) • q.2))
      (fun _ => (0 : ℝ) ^ k • f (T, (0 : E))) := by
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  let θ : ℝ → (ℝ × E) → ℝ × (ℝ × E) :=
    fun s q => (s, (T - s ^ 2 * q.1, s • q.2))
  have hθ : ContDiff ℝ ∞ (Function.uncurry θ) := by
    dsimp only [θ, Function.uncurry_def]
    fun_prop
  have hinner := mapCInfConvergenceOnCompacts_of_tendsto_parameter
    (G := θ) (A := (univ : Set ℝ)) (V := (univ : Set (ℝ × E)))
    isOpen_univ hθ.contDiffOn r (fun _ => mem_univ _) (mem_univ 0) hr
  let H : ℝ × (ℝ × E) → F := fun z => z.1 ^ k • f z.2
  have hH : ContDiffOn ℝ ∞ H ((univ : Set ℝ) ×ˢ V) := by
    exact (contDiffOn_fst.pow k).smul
      (hf.comp contDiffOn_snd (fun _ hz => hz.2))
  have h := mapCInfConvergenceOnCompacts_postcomp_of_limit_mapsTo
    (U := (univ : Set (ℝ × E))) (V := (univ : Set ℝ) ×ˢ V)
    isOpen_univ (isOpen_univ.prod hV) (fun n => θ (r n)) (θ 0) H hinner
    (Eventually.of_forall fun n => (hθ.comp (contDiff_const.prodMk contDiff_id)).contDiffOn)
    ((hθ.comp (contDiff_const.prodMk contDiff_id)).contDiffOn) hH
    (by
      intro q hq
      simpa only [θ, zero_pow (by decide : 2 ≠ 0), zero_mul, zero_smul, sub_zero,
        Set.mem_prod] using
        (⟨mem_univ (0 : ℝ), hT⟩ : ((0 : ℝ), (T, (0 : E))) ∈ (univ : Set ℝ) ×ˢ V))
  simpa only [θ, H, zero_pow (by decide : 2 ≠ 0), zero_mul, zero_smul,
    sub_zero] using h


/-- Every prescribed compact rescaled cylinder eventually lies in the same
physical coordinate neighborhood and physical time band. The index is
chosen before all points of that cylinder. -/
theorem eventually_regular_coordinate_blowup_maps_compact_into_patch
    {U : Set E} (hU : IsOpen U) (hzero : (0 : E) ∈ U)
    {a T b : ℝ} (ha : a < T) (hb : T < b)
    (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0))
    (K : Set (ℝ × E)) (hK : IsCompact K) :
    ∀ᶠ n in atTop, ∀ q ∈ K,
      T - (r n) ^ 2 * q.1 ∈ Ioo a b ∧ (r n) • q.2 ∈ U := by
  have h := regular_coordinate_scaled_coefficient_converges
    (V := (univ : Set (ℝ × E))) isOpen_univ T (mem_univ _)
    (fun z : ℝ × E => z) contDiffOn_id r hr 0
  have hconv : MapCInfConvergenceOnCompacts (univ : Set (ℝ × E))
      (fun n (q : ℝ × E) => (T - (r n) ^ 2 * q.1, (r n) • q.2))
      (fun _ => (T, (0 : E))) := by
    simpa only [pow_zero, one_smul] using h
  exact hconv.eventually_mapsTo hK (subset_univ K) continuousOn_const
    (isOpen_Ioo.prod hU) (fun _ _ => ⟨⟨ha,hb⟩,hzero⟩)

end RicciFlow.VolumeDichotomy.Closing
