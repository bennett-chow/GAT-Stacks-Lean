/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.Compactness.SpatialJetConvergence
import DifferentialGeometry.Analysis.Calculus.PartialDerivative.Parameter
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-! # Mixed derivatives of jointly convergent smooth families -/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped ContDiff Topology
open DifferentialGeometry.Analysis DifferentialGeometry.CheegerGromovCompactness
namespace RicciFlow.Analysis.Compactness
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem deriv_time_eq {f : ℝ × E → F} {z : ℝ × E}
    (hf : DifferentiableAt ℝ f z) :
    deriv (fun t => f (t, z.2)) z.1 = fderiv ℝ f z (1, 0) := by
  exact (hf.hasFDerivAt.comp z.1
    ((hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 z.1))).hasDerivAt.deriv

private theorem time_deriv_smooth {U : Set (ℝ × E)} (hU : IsOpen U)
    {f : ℝ × E → F} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (fun z => deriv (fun t => f (t, z.2)) z.1) U := by
  let L : ((ℝ × E) →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F (1, 0)
  have hd := hf.fderiv_of_isOpen hU (m := ∞) (by simp)
  apply (L.contDiff.comp_contDiffOn hd).congr
  intro z hz
  exact deriv_time_eq ((hf.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp))

/-- Every ordinary time slice derivative is jointly smooth on an open domain. -/
theorem contDiffOn_time_iteratedDeriv {U : Set (ℝ × E)} (hU : IsOpen U)
    {f : ℝ × E → F} (hf : ContDiffOn ℝ ∞ f U) (q : ℕ) :
    ContDiffOn ℝ ∞ (fun z => iteratedDeriv q (fun t => f (t, z.2)) z.1) U := by
  induction q with
  | zero => simpa only [iteratedDeriv_zero] using hf
  | succ q ih =>
    simpa only [iteratedDeriv_succ] using time_deriv_smooth hU ih

/-- Compact smooth convergence controls every ordinary time slice derivative. -/
theorem mapCInfConvergence_time_iteratedDeriv {U : Set (ℝ × E)} (hU : IsOpen U)
    {f : ℕ → ℝ × E → F} {f₀ : ℝ × E → F}
    (h : MapCInfConvergenceOnCompacts U f f₀)
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) U) (hf₀ : ContDiffOn ℝ ∞ f₀ U) (q : ℕ) :
    MapCInfConvergenceOnCompacts U
      (fun n z => iteratedDeriv q (fun t => f n (t, z.2)) z.1)
      (fun z => iteratedDeriv q (fun t => f₀ (t, z.2)) z.1) := by
  induction q with
  | zero => simpa only [iteratedDeriv_zero] using h
  | succ q ih =>
    have hs (n : ℕ) := contDiffOn_time_iteratedDeriv hU (hf n) q
    have hs₀ := contDiffOn_time_iteratedDeriv hU hf₀ q
    let L : ((ℝ × E) →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F (1, 0)
    have hL := mapCInfConvergence_clm hU L (ih.fderivOn hU hs hs₀)
      (fun n => (hs n).fderiv_of_isOpen hU (m := ∞) (by simp))
      (hs₀.fderiv_of_isOpen hU (m := ∞) (by simp))
    apply hL.congr hU
    · intro n z hz
      dsimp only
      rw [iteratedDeriv_succ]
      exact deriv_time_eq (((hs n).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp))
    · intro z hz
      dsimp only
      rw [iteratedDeriv_succ]
      exact deriv_time_eq ((hs₀.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp))

/-- Compact smooth convergence passes to all spatial slice Fréchet derivatives. -/
theorem mapCInfConvergence_spatial_iteratedFDeriv {A : Set ℝ} {V : Set E}
    (hA : IsOpen A) (hV : IsOpen V)
    {f : ℕ → ℝ × E → F} {f₀ : ℝ × E → F}
    (h : MapCInfConvergenceOnCompacts (A ×ˢ V) f f₀)
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) (A ×ˢ V))
    (hf₀ : ContDiffOn ℝ ∞ f₀ (A ×ˢ V)) (r : ℕ) :
    MapCInfConvergenceOnCompacts (A ×ˢ V)
      (fun n z => iteratedFDeriv ℝ r (fun y => f n (z.1, y)) z.2)
      (fun z => iteratedFDeriv ℝ r (fun y => f₀ (z.1, y)) z.2) := by
  induction r with
  | zero =>
    exact mapCInfConvergence_clm (hA.prod hV)
      (continuousMultilinearCurryFin0 ℝ E F).symm.toContinuousLinearEquiv.toContinuousLinearMap
      h hf hf₀
  | succ r ih =>
    have hs (n : ℕ) := spatial_iteratedFDeriv_contDiffOn
      (G := fun t y => f n (t, y)) hV (hf n) r
    have hs₀ := spatial_iteratedFDeriv_contDiffOn
      (G := fun t y => f₀ (t, y)) hV hf₀ r
    have hc := mapCInfConvergence_spatial_fderiv (hA.prod hV) ih hs hs₀
    have hds (n : ℕ) := contDiffOn_spatial_fderiv (hA.prod hV) (hs n)
    have hds₀ := contDiffOn_spatial_fderiv (hA.prod hV) hs₀
    have hL := mapCInfConvergence_clm (hA.prod hV)
      (continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (r + 1) => E) F).symm.toContinuousLinearEquiv.toContinuousLinearMap hc hds hds₀
    apply hL.congr (hA.prod hV)
    · intro n z _
      dsimp only
      rw [iteratedFDeriv_succ_eq_comp_left]
      rfl
    · intro z _
      dsimp only
      rw [iteratedFDeriv_succ_eq_comp_left]
      rfl

/-- Mixed ordinary time and spatial jets converge smoothly on the same open cylinder. -/
theorem mapCInfConvergence_mixed_jets {A : Set ℝ} {V : Set E}
    (hA : IsOpen A) (hV : IsOpen V)
    {f : ℕ → ℝ × E → F} {f₀ : ℝ × E → F}
    (h : MapCInfConvergenceOnCompacts (A ×ˢ V) f f₀)
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) (A ×ˢ V))
    (hf₀ : ContDiffOn ℝ ∞ f₀ (A ×ˢ V)) (q r : ℕ) :
    MapCInfConvergenceOnCompacts (A ×ˢ V)
      (fun n z => iteratedFDeriv ℝ r
        (fun y => iteratedDeriv q (fun t => f n (t, y)) z.1) z.2)
      (fun z => iteratedFDeriv ℝ r
        (fun y => iteratedDeriv q (fun t => f₀ (t, y)) z.1) z.2) :=
  mapCInfConvergence_spatial_iteratedFDeriv hA hV
    (mapCInfConvergence_time_iteratedDeriv (hA.prod hV) h hf hf₀ q)
    (fun n => contDiffOn_time_iteratedDeriv (hA.prod hV) (hf n) q)
    (contDiffOn_time_iteratedDeriv (hA.prod hV) hf₀ q) r

/-- On a uniquely differentiable closed working time set inside the open time domain,
all actual within-time/spatial jets converge uniformly on compact cylinders. -/
theorem tendstoUniformlyOn_mixed_within_jets_of_mapCInf
    {A J : Set ℝ} {V K : Set E} (hA : IsOpen A) (hV : IsOpen V)
    (hJ : UniqueDiffOn ℝ J) (hJc : IsCompact J) (hJA : J ⊆ A)
    (hK : IsCompact K) (hKV : K ⊆ V)
    {f : ℕ → ℝ × E → F} {f₀ : ℝ × E → F}
    (h : MapCInfConvergenceOnCompacts (A ×ˢ V) f f₀)
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) (A ×ˢ V))
    (hf₀ : ContDiffOn ℝ ∞ f₀ (A ×ˢ V)) (q r : ℕ) :
    TendstoUniformlyOn
      (fun n z => iteratedFDeriv ℝ r
        (fun y => iteratedDerivWithin q (fun t => f n (t, y)) J z.1) z.2)
      (fun z => iteratedFDeriv ℝ r
        (fun y => iteratedDerivWithin q (fun t => f₀ (t, y)) J z.1) z.2)
      atTop (J ×ˢ K) := by
  have heq (v : ℝ × E → F) (hv : ContDiffOn ℝ ∞ v (A ×ˢ V))
      (z : ℝ × E) (hz : z ∈ J ×ˢ K) :
      iteratedFDeriv ℝ r (fun y => iteratedDerivWithin q (fun t => v (t, y)) J z.1) z.2 =
        iteratedFDeriv ℝ r (fun y => iteratedDeriv q (fun t => v (t, y)) z.1) z.2 := by
    have hn : (fun y => iteratedDerivWithin q (fun t => v (t, y)) J z.1) =ᶠ[𝓝 z.2]
        (fun y => iteratedDeriv q (fun t => v (t, y)) z.1) := by
      filter_upwards [hV.mem_nhds (hKV hz.2)] with y hy
      apply iteratedDerivWithin_eq_iteratedDeriv hJ _ hz.1
      have hat : ContDiffAt ℝ ∞ v (z.1, y) :=
        hv.contDiffAt ((hA.prod hV).mem_nhds ⟨hJA hz.1, hy⟩)
      exact (hat.comp z.1 (contDiffAt_id.prodMk contDiffAt_const)).of_le (by simp)
    exact (hn.iteratedFDeriv ℝ r).eq_of_nhds
  have hc := mapCInfConvergence_mixed_jets hA hV h hf hf₀ q r
  have ht := tendstoUniformlyOn_of_cPConvergence
    (hc (J ×ˢ K) (hJc.prod hK) (prod_mono hJA hKV) 0)
  exact (ht.congr (Eventually.of_forall (fun n z hz => (heq (f n) (hf n) z hz).symm))).congr_right
    (fun z hz => (heq f₀ hf₀ z hz).symm)

end RicciFlow.Analysis.Compactness
