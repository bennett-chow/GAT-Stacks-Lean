/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.IntegralKernel.SeededIterates
import RicciFlow.Analysis.Integration.CompactSpatialDerivatives

/-!
# Actual finite endpoint derivatives of kernel iterates

On a compact integration space, input seed jets give actual right endpoint
regularity and joint continuity for every finite seeded integral iterate.
Matching an actual input jet at the selected endpoint column identifies the
corresponding output jet with the existing seeded integral construction.
For positive iteration order, mixed endpoint jets act on the first factor and
last seed only, giving exactly the integral chain used in factorial estimates.

All derivative hypotheses concern input factors. A parameterization need not
itself be differentiable if the stated input compositions have the required
actual derivatives. Causality, norm bounds, full joint endpoint regularity,
and transfer from an ambient measure to a compact subtype are separate steps.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology ContDiff
namespace MeasureTheory
open DifferentialGeometry.Integral.Measure

variable {X V : Type*}
  [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [T2Space X] [SecondCountableTopology X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  (ν : Measure X) [IsFiniteMeasure ν]
  (E C : X → X → ℝ) (hE : Continuous (Function.uncurry E))
  (q : V → X) {U : Set V} (hU : IsOpen U) (m : ℕ)
  (hC : ∀ p, ContDiffOn ℝ m (fun v => C p (q v)) U)
  (hj : ∀ k ≤ m, ContinuousOn
    (fun a : V × X => iteratedFDeriv ℝ k (fun v => C a.2 (q v)) a.1) (U ×ˢ univ))

omit [CompactSpace X] [BorelSpace X] [T2Space X] [SecondCountableTopology X]
    [IsFiniteMeasure ν] in
include hE hU in
private theorem product_jets (n : ℕ)
    (hr : ∀ p, ContDiffOn ℝ m (fun v => leftKernelIterateWithSeed ν E C n p (q v)) U)
    (hjr : ∀ k ≤ m, ContinuousOn
      (fun a : V × X => iteratedFDeriv ℝ k
        (fun v => leftKernelIterateWithSeed ν E C n a.2 (q v)) a.1) (U ×ˢ univ))
    (p : X) (k : ℕ) (hk : k ≤ m) :
    ContinuousOn (fun a : V × X => iteratedFDeriv ℝ k
      (fun v => E p a.2 * leftKernelIterateWithSeed ν E C n a.2 (q v)) a.1)
      (U ×ˢ univ) := by
  have he : Continuous (fun a : V × X => E p a.2) :=
    hE.comp (continuous_const.prodMk continuous_snd)
  apply (he.continuousOn.smul (hjr k hk)).congr
  intro a ha
  change iteratedFDeriv ℝ k
    (fun v => E p a.2 * leftKernelIterateWithSeed ν E C n a.2 (q v)) a.1 =
    E p a.2 • iteratedFDeriv ℝ k (fun v => leftKernelIterateWithSeed ν E C n a.2 (q v)) a.1
  simpa only [smul_eq_mul] using (iteratedFDeriv_const_smul_apply' (a := E p a.2)
    (((hr a.2).of_le (by exact_mod_cast hk)).contDiffAt (hU.mem_nhds ha.1)))

include hE hU hC hj in
/-- Actual seeded iterates inherit right endpoint regularity and joint continuity of every
actual endpoint jet from the input seed on an open parameter domain. -/
theorem leftKernelIterateWithSeed_right_regularity (n : ℕ) :
    (∀ p, ContDiffOn ℝ m (fun v => leftKernelIterateWithSeed ν E C n p (q v)) U) ∧
    ∀ k ≤ m, ContinuousOn
      (fun a : V × X => iteratedFDeriv ℝ k
        (fun v => leftKernelIterateWithSeed ν E C n a.2 (q v)) a.1) (U ×ˢ univ) := by
  induction n with
  | zero => exact ⟨hC, hj⟩
  | succ n ih =>
    have hc (p : X) : ContDiffOn ℝ m
        (fun v => ∫ z, E p z * leftKernelIterateWithSeed ν E C n z (q v) ∂ν) U := by
      apply contDiffOn_integral_of_continuous_iteratedFDeriv hU
      · intro z
        exact contDiffOn_const.mul (ih.1 z)
      · exact product_jets ν E C hE q hU m n ih.1 ih.2 p
    refine ⟨hc, ?_⟩
    intro k hk
    have hki (p : X) (v : V) (hv : v ∈ U) :
        iteratedFDeriv ℝ k
          (fun w => ∫ z, E p z * leftKernelIterateWithSeed ν E C n z (q w) ∂ν) v =
        ∫ z, E p z • iteratedFDeriv ℝ k
          (fun w => leftKernelIterateWithSeed ν E C n z (q w)) v ∂ν := by
      rw [iteratedFDeriv_integral_of_continuous_iteratedFDeriv hU
        (fun z => contDiffOn_const.mul (ih.1 z))
        (product_jets ν E C hE q hU m n ih.1 ih.2 p) hk hv]
      apply integral_congr_ae
      exact Eventually.of_forall fun z => by
        simpa only [smul_eq_mul, Pi.smul_apply] using (iteratedFDeriv_const_smul_apply' (a := E p z)
          (((ih.1 z).of_le (by exact_mod_cast hk)).contDiffAt (hU.mem_nhds hv)))
    have hi : ContinuousOn (fun a : V × X => ∫ z, E a.2 z • iteratedFDeriv ℝ k
        (fun w => leftKernelIterateWithSeed ν E C n z (q w)) a.1 ∂ν) (U ×ˢ univ) := by
      apply continuousOn_integral_of_compact_support isCompact_univ
      · have he : Continuous (fun a : (V × X) × X => E a.1.2 a.2) :=
          hE.comp (continuous_fst.snd.prodMk continuous_snd)
        exact he.continuousOn.smul ((ih.2 k hk).comp
          (continuous_fst.fst.prodMk continuous_snd).continuousOn
          (fun a ha => ⟨ha.1.1, mem_univ _⟩))
      · intro a z _ hz
        exact (hz (mem_univ z)).elim
    apply hi.congr
    intro a ha
    exact hki a.2 a.1 ha.1

include hE hU hC hj in
/-- Every actual right endpoint jet is the actual seeded iterate of the matching input jet. -/
theorem iteratedFDeriv_leftKernelIterateWithSeed_right_apply
    (n k : ℕ) (hk : k ≤ m) (v : V) (hv : v ∈ U)
    (w : Fin k → V) (D : X → X → ℝ)
    (hD : ∀ z, iteratedFDeriv ℝ k (fun u => C z (q u)) v w = D z (q v)) (p : X) :
    iteratedFDeriv ℝ k (fun u => leftKernelIterateWithSeed ν E C n p (q u)) v w =
      leftKernelIterateWithSeed ν E D n p (q v) := by
  induction n generalizing p with
  | zero => exact hD p
  | succ n ih =>
    obtain ⟨hr, hjr⟩ :=
      leftKernelIterateWithSeed_right_regularity ν E C hE q hU m hC hj n
    change (iteratedFDeriv ℝ k
      (fun u => ∫ z, E p z * leftKernelIterateWithSeed ν E C n z (q u) ∂ν) v) w =
      ∫ z, E p z * leftKernelIterateWithSeed ν E D n z (q v) ∂ν
    rw [iteratedFDeriv_integral_of_continuous_iteratedFDeriv hU
      (fun z => contDiffOn_const.mul (hr z))
      (product_jets ν E C hE q hU m n hr hjr p) hk hv]
    have hint : Integrable (fun z => iteratedFDeriv ℝ k
        (fun u => E p z * leftKernelIterateWithSeed ν E C n z (q u)) v) ν := by
      have hc : Continuous (fun z => iteratedFDeriv ℝ k
          (fun u => E p z * leftKernelIterateWithSeed ν E C n z (q u)) v) := by
        rw [← continuousOn_univ]
        exact (product_jets ν E C hE q hU m n hr hjr p k hk).comp
          (continuous_const.prodMk continuous_id).continuousOn
          (fun z _ => ⟨hv, mem_univ z⟩)
      exact integrableOn_univ.mp (hc.continuousOn.integrableOn_compact isCompact_univ)
    rw [ContinuousMultilinearMap.integral_apply hint]
    apply integral_congr_ae
    exact Eventually.of_forall fun z => by
      have hd := iteratedFDeriv_const_smul_apply' (a := E p z)
        (((hr z).of_le (by exact_mod_cast hk)).contDiffAt (hU.mem_nhds hv))
      simp only [smul_eq_mul] at hd
      dsimp only
      rw [hd, smul_apply, smul_eq_mul, ih z]

include hU in
private theorem weighted_jet
    (A : V → X → ℝ) (f : X → ℝ) (hf : Continuous f)
    (hA : ∀ z, ContDiffOn ℝ m (fun v => A v z) U)
    (hjA : ∀ k ≤ m, ContinuousOn
      (fun a : V × X => iteratedFDeriv ℝ k (fun v => A v a.2) a.1) (U ×ˢ univ))
    (k : ℕ) (hk : k ≤ m) (v : V) (hv : v ∈ U) (w : Fin k → V)
    (D : X → ℝ) (hD : ∀ z, iteratedFDeriv ℝ k (fun u => A u z) v w = D z) :
    iteratedFDeriv ℝ k (fun u => ∫ z, A u z * f z ∂ν) v w = ∫ z, D z * f z ∂ν := by
  have hprod (j : ℕ) (hj : j ≤ m) : ContinuousOn
      (fun a : V × X => iteratedFDeriv ℝ j (fun u => A u a.2 * f a.2) a.1)
      (U ×ˢ univ) := by
    apply ((hf.comp continuous_snd).continuousOn.smul (hjA j hj)).congr
    intro a ha
    change iteratedFDeriv ℝ j (fun u => A u a.2 * f a.2) a.1 =
      f a.2 • iteratedFDeriv ℝ j (fun u => A u a.2) a.1
    simpa only [smul_eq_mul, mul_comm] using (iteratedFDeriv_const_smul_apply'
      (a := f a.2) (((hA a.2).of_le (by exact_mod_cast hj)).contDiffAt (hU.mem_nhds ha.1)))
  rw [iteratedFDeriv_integral_of_continuous_iteratedFDeriv hU
    (fun z => (hA z).mul contDiffOn_const) hprod hk hv]
  have hint : Integrable (fun z => iteratedFDeriv ℝ k (fun u => A u z * f z) v) ν := by
    have hc : Continuous (fun z => iteratedFDeriv ℝ k (fun u => A u z * f z) v) := by
      rw [← continuousOn_univ]
      exact (hprod k hk).comp (continuous_const.prodMk continuous_id).continuousOn
        (fun z _ => ⟨hv, mem_univ z⟩)
    exact integrableOn_univ.mp (hc.continuousOn.integrableOn_compact isCompact_univ)
  rw [ContinuousMultilinearMap.integral_apply hint]
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by
    have hd := iteratedFDeriv_const_smul_apply' (a := f z)
      (((hA z).of_le (by exact_mod_cast hk)).contDiffAt (hU.mem_nhds hv))
    have hd' : iteratedFDeriv ℝ k (fun u => A u z * f z) v =
        f z • iteratedFDeriv ℝ k (fun u => A u z) v := by
      simpa only [smul_eq_mul, mul_comm] using hd
    dsimp only
    rw [hd', smul_apply, smul_eq_mul, hD z, mul_comm]

include hE hU hC hj in
/-- Actual mixed endpoint jets differentiate only the first factor and the final seed. -/
theorem iteratedFDeriv_leftKernelIterateWithSeed_mixed_apply
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (p : W → X) {T : Set W} (hT : IsOpen T) (l : ℕ)
    (hL : ∀ z, ContDiffOn ℝ l (fun u => E (p u) z) T)
    (hjL : ∀ j ≤ l, ContinuousOn
      (fun a : W × X => iteratedFDeriv ℝ j (fun u => E (p u) a.2) a.1) (T ×ˢ univ))
    (n a b : ℕ) (ha : a ≤ l) (hb : b ≤ m)
    (u : W) (hu : u ∈ T) (v : V) (hv : v ∈ U)
    (w : Fin a → W) (z : Fin b → V) (B D : X → X → ℝ)
    (hB : ∀ x, iteratedFDeriv ℝ a (fun u => E (p u) x) u w = B (p u) x)
    (hD : ∀ x, iteratedFDeriv ℝ b (fun v => C x (q v)) v z = D x (q v)) :
    iteratedFDeriv ℝ a (fun u => iteratedFDeriv ℝ b
      (fun v => leftKernelIterateWithSeed ν E C (n + 1) (p u) (q v)) v z) u w =
      ∫ x, B (p u) x * leftKernelIterateWithSeed ν E D n x (q v) ∂ν := by
  have hid (y : X) := iteratedFDeriv_leftKernelIterateWithSeed_right_apply
    ν E C hE q hU m hC hj (n + 1) b hb v hv z D hD y
  simp_rw [hid]
  change iteratedFDeriv ℝ a
    (fun u => ∫ x, E (p u) x * leftKernelIterateWithSeed ν E D n x (q v) ∂ν) u w = _
  have hf : Continuous (fun x => leftKernelIterateWithSeed ν E D n x (q v)) := by
    have hc : Continuous (fun x => iteratedFDeriv ℝ b
        (fun v => leftKernelIterateWithSeed ν E C n x (q v)) v) := by
      rw [← continuousOn_univ]
      exact ((leftKernelIterateWithSeed_right_regularity ν E C hE q hU m hC hj n).2 b hb).comp
        (continuous_const.prodMk continuous_id).continuousOn
        (fun x _ => ⟨hv, mem_univ x⟩)
    apply (hc.eval_const z).congr
    intro x
    exact iteratedFDeriv_leftKernelIterateWithSeed_right_apply
      ν E C hE q hU m hC hj n b hb v hv z D hD x
  exact weighted_jet ν hT l (fun u x => E (p u) x)
    (fun x => leftKernelIterateWithSeed ν E D n x (q v)) hf hL hjL a ha u hu w
    (fun x => B (p u) x) hB

end MeasureTheory
