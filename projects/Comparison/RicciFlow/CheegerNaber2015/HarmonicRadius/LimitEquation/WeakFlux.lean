/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.LimitEquation.FirstJets

/-! # Weak Euclidean divergence in the fixed parameter basis -/

noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
namespace DifferentialGeometry.HarmonicRadius
open Tensor.Coordinates

variable {n : ℕ}
local notation "E" => Coordinates n
local notation "I" => ModelIndex n

def fluxTest (Y : I → E → ℝ) (f ψ : E → ℝ) (x : E) : ℝ :=
  ψ x * f x + ∑ i, partialDeriv i ψ x * Y i x

def HasCoordinateDivergence (U : Set E) (Y : I → E → ℝ) (f : E → ℝ) : Prop :=
  ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
    (∫ x, fluxTest Y f ψ x) = 0

theorem tsupport_fluxTest_subset (Y : I → E → ℝ) (f ψ : E → ℝ) :
    tsupport (fluxTest Y f ψ) ⊆ tsupport ψ := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra h
  exact hx (by simp [fluxTest, image_eq_zero_of_notMem_tsupport h, partialDeriv,
    fderiv_of_notMem_tsupport ℝ h])

theorem contDiffOn_coordinateDiv {U : Set E} (hU : IsOpen U) {Y : I → E → ℝ}
    (hY : ∀ i, ContDiffOn ℝ ∞ (Y i) U) : ContDiffOn ℝ ∞ (coordinateDiv Y) U :=
  ContDiffOn.sum fun i _ => contDiffOn_partialDeriv hU (hY i) i

theorem hasCoordinateDivergence_of_contDiffOn {U : Set E} (hU : IsOpen U) {Y : I → E → ℝ}
    (hY : ∀ i, ContDiffOn ℝ ∞ (Y i) U) : HasCoordinateDivergence U Y (coordinateDiv Y) := by
  intro ψ hψ hψc hψU
  let K := tsupport ψ
  have hK : IsCompact K := hψc
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) (fun x hx =>
    image_eq_zero_of_notMem_tsupport (fun h => hx (tsupport_fluxTest_subset _ _ _ h)))]
  have hid := setIntegral_coordinateDiv_cutoff_product hU hK hψU hψ (Subset.rfl : tsupport ψ ⊆ K)
    (contDiffOn_const (c := (1 : ℝ))) hY
  apply Eq.trans _ hid
  apply setIntegral_congr_fun hK.measurableSet
  intro x hx
  have hprod := coordinateDiv_cutoff_product (hψ.differentiable (by simp) x)
    (differentiableAt_const (x := x) (1 : ℝ))
    (fun i => ((hY i).contDiffAt (hU.mem_nhds (hψU hx))).differentiableAt (by simp))
  simpa [fluxTest, partialDeriv] using hprod.symm

theorem HasCoordinateDivergence.of_joint_limit {U : Set E} (hU : IsOpen U)
    {Y : ℕ → I → E → ℝ} {f : ℕ → E → ℝ} {Z : I → E → ℝ} {g : E → ℝ}
    (hw : ∀ s, HasCoordinateDivergence U (Y s) (f s))
    (hcY : ∀ s i, ContinuousOn (Y s i) U) (hcf : ∀ s, ContinuousOn (f s) U)
    (hcZ : ∀ i, ContinuousOn (Z i) U) (hcg : ContinuousOn g U)
    (hY : ∀ x ∈ U, ∀ i, Tendsto (fun p : ℕ × E => Y p.1 i p.2) (atTop ×ˢ 𝓝 x) (𝓝 (Z i x)))
    (hf : ∀ x ∈ U, Tendsto (fun p : ℕ × E => f p.1 p.2) (atTop ×ˢ 𝓝 x) (𝓝 (g x))) :
    HasCoordinateDivergence U Z g := by
  intro ψ hψ hψc hψU
  let K := tsupport ψ
  have hK : IsCompact K := hψc
  have hψ' i : Continuous (partialDeriv i ψ) := (hψ.continuous_fderiv (by simp)).clm_apply
    continuous_const
  have htest {Q : I → E → ℝ} {b : E → ℝ} (hQ : ∀ i, ContinuousOn (Q i) U)
      (hb : ContinuousOn b U) : ContinuousOn (fluxTest Q b ψ) U :=
    (hψ.continuous.continuousOn.mul hb).add (continuousOn_finsetSum _ fun i _ =>
      (hψ' i).continuousOn.mul (hQ i))
  have hjoint : ∀ x ∈ U, Tendsto (fun p : ℕ × E => fluxTest (Y p.1) (f p.1) ψ p.2)
      (atTop ×ˢ 𝓝 x) (𝓝 (fluxTest Z g ψ x)) := fun x hx =>
    ((hψ.continuous.continuousAt.tendsto.comp tendsto_snd).mul (hf x hx)).add
      (tendsto_finsetSum _ fun i _ => ((hψ' i).continuousAt.tendsto.comp tendsto_snd).mul
        (hY x hx i))
  have hlim := (compactConvergenceOn_iff_tendsto_prod hU
    (f := fun s => fluxTest (Y s) (f s) ψ) (htest hcZ hcg)).2 hjoint K hK hψU
  have hI := tendsto_integral_on_compact_of_uniform (μ := volume) hK
    (Eventually.of_forall fun s => (htest (hcY s) (hcf s)).mono hψU)
    ((htest hcZ hcg).mono hψU) hlim
  have hEq (Q : I → E → ℝ) (b : E → ℝ) :
      (∫ x in K, fluxTest Q b ψ x) = ∫ x, fluxTest Q b ψ x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
      image_eq_zero_of_notMem_tsupport (fun hs => hx (tsupport_fluxTest_subset _ _ _ hs))
  rw [← hEq Z g]
  apply tendsto_nhds_unique hI
  apply (tendsto_congr' (Eventually.of_forall fun s => ?_)).mpr tendsto_const_nhds
  exact (hEq ..).trans (hw s ψ hψ hψc hψU)

end DifferentialGeometry.HarmonicRadius
