/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Parametrix.AnnularGaussianMixedJets
import RicciFlow.Analysis.Heat.Parametrix.GaussianResidualPowers

/-! # Sharp mixed jets of the exact two-term Gaussian residual -/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace HeatParametrix
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- A real-power Gaussian with a smooth signed amplitude is smooth at every
positive gap in its open domain. -/
theorem contDiffAt_gaussian_rpow_amplitude {U : Set ((E × ℝ) × ℝ)} (hU : IsOpen U)
    {S A : ((E × ℝ) × ℝ) → ℝ} (hS : ContDiffOn ℝ ∞ S U) (hA : ContDiffOn ℝ ∞ A U)
    (a : ℝ) {x : (E × ℝ) × ℝ} (hx : x ∈ U) (ht : 0 < x.2) :
    ContDiffAt ℝ ∞ (fun z => z.2 ^ a * Real.exp (-S z / z.2) * A z) x := by
  have hs := hS.contDiffAt (hU.mem_nhds hx)
  have ha := hA.contDiffAt (hU.mem_nhds hx)
  exact ((contDiffAt_snd.rpow_const_of_ne ht.ne').mul
    ((hs.neg.div contDiffAt_snd ht.ne').exp)).mul ha

/-- The actual two-term residual has the principal sharp mixed time power.
The same positive constants work on the entire compact core. -/
theorem exists_gaussian_two_term_mixed_jet_bound {U K : Set ((E × ℝ) × ℝ)}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {S A B : ((E × ℝ) × ℝ) → ℝ} (hS : ContDiffOn ℝ ∞ S U)
    (hA : ContDiffOn ℝ ∞ A U) (hB : ContDiffOn ℝ ∞ B U)
    (hS0 : ∀ z ∈ U, 0 ≤ S z) {c : ℝ} (hc : 0 < c)
    (hzero : ∀ z ∈ U, S z < c → B z = 0) (d H : ℝ) (N k l : ℕ) :
    ∃ C > 0, ∀ x ∈ K, 0 < x.2 → x.2 ≤ H →
      ∀ (v : Fin k → E) (w : Fin l → ℝ × ℝ) (σ : Equiv.Perm (Fin (k + l))),
      ‖(iteratedFDeriv ℝ (k + l)
        (fun z => gaussianPhase d z.2 (S z) * (z.2 ^ N * A z + z.2⁻¹ * B z)) x)
        ((Fin.append (fun j => ((v j, 0), 0)) (fun j => (((0 : E), (w j).1), (w j).2))) ∘ σ)‖ ≤
        C * x.2 ^ ((N : ℝ) - d / 2 - (k : ℝ) / 2 - l) *
          Real.exp (-S x / (16 * x.2)) * (∏ i, ‖v i‖) * (∏ i, ‖w i‖) := by
  let T := fun z => S z / 4
  have hT : ContDiffOn ℝ ∞ T U := hS.div_const 4
  have hT0 : ∀ z ∈ U, 0 ≤ T z := fun z hz => div_nonneg (hS0 z hz) (by norm_num)
  obtain ⟨CA, hCA, ha⟩ := exists_compact_gaussian_mixed_jet_bound_all_gaps
    hU hK hKU hT hA hT0 ((N : ℝ) - d / 2) k l
  obtain ⟨CB, hCB, hb⟩ := exists_annular_gaussian_mixed_jet_bound
    hU hK hKU hT hB hT0 (show 0 < c / 4 by positivity)
    (fun z hz ht => hzero z hz (by dsimp [T] at ht; linarith))
    (-1 - d / 2) ((N : ℝ) - d / 2) H k l
  let Z := (4 * Real.pi) ^ (-d / 2)
  have hZ : 0 < Z := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨Z * (CA + CB), by positivity, ?_⟩
  intro x hx ht hH v w σ
  let F := fun z => z.2 ^ ((N : ℝ) - d / 2) * Real.exp (-T z / z.2) * A z
  let G := fun z => z.2 ^ (-1 - d / 2) * Real.exp (-T z / z.2) * B z
  have hf : ContDiffAt ℝ (k + l) F x :=
    (contDiffAt_gaussian_rpow_amplitude hU hT hA _ (hKU hx) ht).of_le (by simp)
  have hg : ContDiffAt ℝ (k + l) G x :=
    (contDiffAt_gaussian_rpow_amplitude hU hT hB _ (hKU hx) ht).of_le (by simp)
  have heq : (fun z => gaussianPhase d z.2 (S z) * (z.2 ^ N * A z + z.2⁻¹ * B z))
      =ᶠ[𝓝 x] Z • (F + G) := by
    filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds ht] with z hz
    exact gaussianPhase_mul_two_term_rpow d (S z) (A z) (B z) N hz
  rw [(heq.iteratedFDeriv ℝ (k + l)).eq_of_nhds,
    iteratedFDeriv_const_smul_apply (f := F + G) (a := Z) (hf.add hg),
    iteratedFDeriv_add_apply hf hg]
  simp only [smul_apply, add_apply,
    norm_smul, Real.norm_eq_abs, abs_of_pos hZ]
  have ha' := ha x hx ht v w σ
  have hb' := hb x hx ht hH v w σ
  have he : Real.exp (-T x / (2 * x.2)) ≤ Real.exp (-T x / (4 * x.2)) := by
    apply Real.exp_le_exp.mpr
    have hp := hT0 x (hKU hx)
    field_simp
    nlinarith
  have ha'' : ‖(iteratedFDeriv ℝ (k + l) F x)
      ((Fin.append (fun j => ((v j, 0), 0)) (fun j => (((0 : E), (w j).1), (w j).2))) ∘ σ)‖ ≤
      CA * x.2 ^ ((N : ℝ) - d / 2 - (k : ℝ) / 2 - l) *
        Real.exp (-T x / (4 * x.2)) * (∏ i, ‖v i‖) * (∏ i, ‖w i‖) := by
    exact ha'.trans (by gcongr)
  have hs : -T x / (4 * x.2) = -S x / (16 * x.2) := by dsimp [T]; ring
  calc
    _ ≤ Z * (‖(iteratedFDeriv ℝ (k + l) F x)
        ((Fin.append (fun j => ((v j, 0), 0)) (fun j => (((0 : E), (w j).1), (w j).2))) ∘ σ)‖ +
        ‖(iteratedFDeriv ℝ (k + l) G x)
        ((Fin.append (fun j => ((v j, 0), 0)) (fun j => (((0 : E), (w j).1), (w j).2))) ∘ σ)‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) hZ.le
    _ ≤ Z * (CA * x.2 ^ ((N : ℝ) - d / 2 - (k : ℝ) / 2 - l) *
        Real.exp (-T x / (4 * x.2)) * (∏ i, ‖v i‖) * (∏ i, ‖w i‖) +
      CB * x.2 ^ ((N : ℝ) - d / 2 - (k : ℝ) / 2 - l) *
        Real.exp (-T x / (4 * x.2)) * (∏ i, ‖v i‖) * (∏ i, ‖w i‖)) := by gcongr
    _ = _ := by rw [hs]; ring

end HeatParametrix
