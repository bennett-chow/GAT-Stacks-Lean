/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.Compactness.WithinJetConvergence
import RicciFlow.Analysis.Calculus.CylinderDifferential
import DifferentialGeometry.Analysis.Calculus.MapConvergence.Jet

/-! # Mixed jets from full within-jets on cylinders

Time derivatives remain within the original time set. Ordinary spatial
derivatives are justified only by the explicitly open spatial set.
-/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace RicciFlow.Analysis.Calculus.Compactness
open DifferentialGeometry.Analysis
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem spatial_eq {J : Set ℝ} {U : Set E} (hU : IsOpen U)
    {f : ℝ × E → F} (hf : DifferentiableOn ℝ f (J ×ˢ U))
    {p : ℝ × E} (hp : p ∈ J ×ˢ U) :
    fderiv ℝ (fun y => f (p.1, y)) p.2 =
      (fderivWithin ℝ f (J ×ˢ U) p).comp (ContinuousLinearMap.inr ℝ ℝ E) := by
  have hi := (hasFDerivAt_const (𝕜 := ℝ) p.1 p.2).prodMk (hasFDerivAt_id p.2)
  exact (((hf p hp).hasFDerivWithinAt.comp (s := U) (t := J ×ˢ U) p.2
    hi.hasFDerivWithinAt (fun y hy => ⟨hp.1, hy⟩)).hasFDerivAt
      (hU.mem_nhds hp.2)).fderiv

private theorem temporal_eq {J : Set ℝ} {U : Set E} (hJ : UniqueDiffOn ℝ J)
    {f : ℝ × E → F} (hf : DifferentiableOn ℝ f (J ×ˢ U))
    {p : ℝ × E} (hp : p ∈ J ×ˢ U) :
    derivWithin (fun t => f (t, p.2)) J p.1 =
      fderivWithin ℝ f (J ×ˢ U) p (1, 0) := by
  have hi : HasDerivWithinAt (fun t : ℝ => (t, p.2)) ((1, 0) : ℝ × E) J p.1 :=
    (hasDerivWithinAt_id p.1 J).prodMk (hasDerivWithinAt_const p.1 J p.2)
  exact ((hf p hp).hasFDerivWithinAt.comp_hasDerivWithinAt (t := J ×ˢ U) p.1 hi
    (fun t ht => ⟨ht, hp.2⟩)).derivWithin (hJ p.1 hp.1)

/-- Spatial differentiation preserves convergence of full within-jets, with the
original closed time set unchanged. -/
theorem tendstoUniformlyOn_within_jets_spatial_fderiv
    {J : Set ℝ} {U : Set E} {Q : Set (ℝ × E)}
    (hJ : UniqueDiffOn ℝ J) (hU : IsOpen U) (hQ : Q ⊆ J ×ˢ U)
    {f : ℕ → ℝ × E → F} {g : ℝ × E → F}
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) (J ×ˢ U))
    (hg : ContDiffOn ℝ ∞ g (J ×ˢ U))
    (h : ∀ k, TendstoUniformlyOn
      (fun n => iteratedFDerivWithin ℝ k (f n) (J ×ˢ U))
      (iteratedFDerivWithin ℝ k g (J ×ˢ U)) atTop Q) (k : ℕ) :
    TendstoUniformlyOn
      (fun n => iteratedFDerivWithin ℝ k
        (fun p => fderiv ℝ (fun y => f n (p.1, y)) p.2) (J ×ˢ U))
      (iteratedFDerivWithin ℝ k
        (fun p => fderiv ℝ (fun y => g (p.1, y)) p.2) (J ×ˢ U)) atTop Q := by
  let L := (ContinuousLinearMap.compL ℝ E (ℝ × E) F).flip
    (ContinuousLinearMap.inr ℝ ℝ E)
  have hs := hJ.prod hU.uniqueDiffOn
  have hc := tendstoUniformlyOn_within_jets_clm hs hQ
    (fun n => (hf n).fderivWithin (m := ∞) hs (by simp))
    (hg.fderivWithin (m := ∞) hs (by simp))
    (tendstoUniformlyOn_within_jets_fderiv hs hQ h) L
  exact tendstoUniformlyOn_within_jets_congr hQ
    (fun n p hp => (spatial_eq hU ((hf n).differentiableOn (by simp)) hp).symm)
    (fun p hp => (spatial_eq hU (hg.differentiableOn (by simp)) hp).symm) hc k

/-- Taking a time derivative within the original time set preserves full jet
convergence, including its boundary faces. -/
theorem tendstoUniformlyOn_within_jets_time_deriv
    {J : Set ℝ} {U : Set E} {Q : Set (ℝ × E)}
    (hJ : UniqueDiffOn ℝ J) (hU : IsOpen U) (hQ : Q ⊆ J ×ˢ U)
    {f : ℕ → ℝ × E → F} {g : ℝ × E → F}
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) (J ×ˢ U))
    (hg : ContDiffOn ℝ ∞ g (J ×ˢ U))
    (h : ∀ k, TendstoUniformlyOn
      (fun n => iteratedFDerivWithin ℝ k (f n) (J ×ˢ U))
      (iteratedFDerivWithin ℝ k g (J ×ˢ U)) atTop Q) (k : ℕ) :
    TendstoUniformlyOn
      (fun n => iteratedFDerivWithin ℝ k
        (fun p => derivWithin (fun t => f n (t, p.2)) J p.1) (J ×ˢ U))
      (iteratedFDerivWithin ℝ k
        (fun p => derivWithin (fun t => g (t, p.2)) J p.1) (J ×ˢ U)) atTop Q := by
  let L : ((ℝ × E) →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F (1, 0)
  have hs := hJ.prod hU.uniqueDiffOn
  have hc := tendstoUniformlyOn_within_jets_clm hs hQ
    (fun n => (hf n).fderivWithin (m := ∞) hs (by simp))
    (hg.fderivWithin (m := ∞) hs (by simp))
    (tendstoUniformlyOn_within_jets_fderiv hs hQ h) L
  exact tendstoUniformlyOn_within_jets_congr hQ
    (fun n p hp => (temporal_eq hJ ((hf n).differentiableOn (by simp)) hp).symm)
    (fun p hp => (temporal_eq hJ (hg.differentiableOn (by simp)) hp).symm) hc k

/-- Spatial differentiation preserves smoothness on a cylinder with closed time faces. -/
theorem contDiffOn_spatial_fderiv_cylinder {J : Set ℝ} {U : Set E}
    (hJ : UniqueDiffOn ℝ J) (hU : IsOpen U)
    {f : ℝ × E → F} (hf : ContDiffOn ℝ ∞ f (J ×ˢ U)) :
    ContDiffOn ℝ ∞ (fun p => fderiv ℝ (fun y => f (p.1, y)) p.2) (J ×ˢ U) := by
  let L := (ContinuousLinearMap.compL ℝ E (ℝ × E) F).flip
    (ContinuousLinearMap.inr ℝ ℝ E)
  exact (L.contDiff.comp_contDiffOn
    (hf.fderivWithin (m := ∞) (hJ.prod hU.uniqueDiffOn) (by simp))).congr
      (fun p hp => spatial_eq hU (hf.differentiableOn (by simp)) hp)

/-- The actual spatial two-jet is jointly smooth through the time boundary. -/
theorem contDiffOn_spatial_jet2_cylinder {J : Set ℝ} {U : Set E}
    (hJ : UniqueDiffOn ℝ J) (hU : IsOpen U)
    {f : ℝ × E → F} (hf : ContDiffOn ℝ ∞ f (J ×ˢ U)) :
    ContDiffOn ℝ ∞ (fun p => jet2 (fun y => f (p.1, y)) p.2) (J ×ˢ U) := by
  have hd := contDiffOn_spatial_fderiv_cylinder hJ hU hf
  exact hf.prodMk (hd.prodMk (contDiffOn_spatial_fderiv_cylinder hJ hU hd))

/-- The actual spatial two-jet retains convergence of every full within-jet. -/
theorem tendstoUniformlyOn_within_jets_spatial_jet2
    {J : Set ℝ} {U : Set E} {Q : Set (ℝ × E)}
    (hJ : UniqueDiffOn ℝ J) (hU : IsOpen U) (hQ : Q ⊆ J ×ˢ U)
    {f : ℕ → ℝ × E → F} {g : ℝ × E → F}
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) (J ×ˢ U))
    (hg : ContDiffOn ℝ ∞ g (J ×ˢ U))
    (h : ∀ k, TendstoUniformlyOn
      (fun n => iteratedFDerivWithin ℝ k (f n) (J ×ˢ U))
      (iteratedFDerivWithin ℝ k g (J ×ˢ U)) atTop Q) (k : ℕ) :
    TendstoUniformlyOn
      (fun n => iteratedFDerivWithin ℝ k (fun p => jet2 (fun y => f n (p.1, y)) p.2)
        (J ×ˢ U))
      (iteratedFDerivWithin ℝ k (fun p => jet2 (fun y => g (p.1, y)) p.2)
        (J ×ˢ U)) atTop Q := by
  have hdf (n : ℕ) := contDiffOn_spatial_fderiv_cylinder hJ hU (hf n)
  have hdg := contDiffOn_spatial_fderiv_cylinder hJ hU hg
  have hddf (n : ℕ) := contDiffOn_spatial_fderiv_cylinder hJ hU (hdf n)
  have hddg := contDiffOn_spatial_fderiv_cylinder hJ hU hdg
  have hd := tendstoUniformlyOn_within_jets_spatial_fderiv hJ hU hQ hf hg h
  have hdd := tendstoUniformlyOn_within_jets_spatial_fderiv hJ hU hQ hdf hdg hd
  exact tendstoUniformlyOn_within_jets_prod (hJ.prod hU.uniqueDiffOn) hQ hf hg
    (fun n => (hdf n).prodMk (hddf n)) (hdg.prodMk hddg) h
    (tendstoUniformlyOn_within_jets_prod (hJ.prod hU.uniqueDiffOn) hQ
      hdf hdg hddf hddg hd hdd) k

/-- Full within-jet convergence controls all actual time-within/spatial mixed
jets on the same observation set. No time extension or interior replacement is used. -/
theorem tendstoUniformlyOn_mixed_jets_of_full_within_jets
    {J : Set ℝ} {U : Set E} {Q : Set (ℝ × E)}
    (hJ : UniqueDiffOn ℝ J) (hU : IsOpen U) (hQ : Q ⊆ J ×ˢ U)
    {f : ℕ → ℝ × E → F} {g : ℝ × E → F}
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) (J ×ˢ U))
    (hg : ContDiffOn ℝ ∞ g (J ×ˢ U))
    (h : ∀ k, TendstoUniformlyOn
      (fun n => iteratedFDerivWithin ℝ k (f n) (J ×ˢ U))
      (iteratedFDerivWithin ℝ k g (J ×ˢ U)) atTop Q) (q r : ℕ) :
    TendstoUniformlyOn (fun n p => iteratedFDeriv ℝ r
      (fun y => iteratedDerivWithin q (fun t => f n (t, y)) J p.1) p.2)
      (fun p => iteratedFDeriv ℝ r
        (fun y => iteratedDerivWithin q (fun t => g (t, y)) J p.1) p.2) atTop Q := by
  let T (v : ℝ × E → F) (j : ℕ) (p : ℝ × E) :=
    iteratedDerivWithin j (fun t => v (t, p.2)) J p.1
  have hTs (v : ℝ × E → F) (hv : ContDiffOn ℝ ∞ v (J ×ˢ U)) (j : ℕ) :
      ContDiffOn ℝ ∞ (T v j) (J ×ˢ U) :=
    time_iteratedDerivWithin_contDiffOn (G := fun t y => v (t, y)) hJ hU hv j
  have ht (j : ℕ) : ∀ k, TendstoUniformlyOn
      (fun n => iteratedFDerivWithin ℝ k (T (f n) j) (J ×ˢ U))
      (iteratedFDerivWithin ℝ k (T g j) (J ×ˢ U)) atTop Q := by
    induction j with
    | zero => simpa only [T, iteratedDerivWithin_zero] using h
    | succ j ih =>
      simpa only [T, iteratedDerivWithin_succ] using
        tendstoUniformlyOn_within_jets_time_deriv hJ hU hQ
          (fun n => hTs (f n) (hf n) j) (hTs g hg j) ih
  let X (v : ℝ × E → F) (j : ℕ) (p : ℝ × E) :=
    iteratedFDeriv ℝ j (fun y => T v q (p.1, y)) p.2
  have hXs (v : ℝ × E → F) (hv : ContDiffOn ℝ ∞ v (J ×ˢ U)) (j : ℕ) :
      ContDiffOn ℝ ∞ (X v j) (J ×ˢ U) :=
    spatial_iteratedFDeriv_contDiffOn (G := fun t y => T v q (t, y)) hU (hTs v hv q) j
  have hx (j : ℕ) : ∀ k, TendstoUniformlyOn
      (fun n => iteratedFDerivWithin ℝ k (X (f n) j) (J ×ˢ U))
      (iteratedFDerivWithin ℝ k (X g j) (J ×ˢ U)) atTop Q := by
    induction j with
    | zero =>
      exact tendstoUniformlyOn_within_jets_clm (hJ.prod hU.uniqueDiffOn) hQ
        (fun n => hTs (f n) (hf n) q) (hTs g hg q) (ht q)
        (continuousMultilinearCurryFin0 ℝ E F).symm.toContinuousLinearEquiv.toContinuousLinearMap
    | succ j ih =>
      have hd := tendstoUniformlyOn_within_jets_spatial_fderiv hJ hU hQ
        (fun n => hXs (f n) (hf n) j) (hXs g hg j) ih
      exact tendstoUniformlyOn_within_jets_clm (hJ.prod hU.uniqueDiffOn) hQ
        (fun n => contDiffOn_spatial_fderiv_cylinder hJ hU (hXs (f n) (hf n) j))
        (contDiffOn_spatial_fderiv_cylinder hJ hU (hXs g hg j)) hd
        (continuousMultilinearCurryLeftEquiv ℝ
          (fun _ : Fin (j + 1) => E) F).symm.toContinuousLinearEquiv.toContinuousLinearMap
  exact (continuousMultilinearCurryFin0 ℝ (ℝ × E) (E [×r]→L[ℝ] F)).isometry.uniformContinuous
    |>.comp_tendstoUniformlyOn (hx r 0)

end RicciFlow.Analysis.Calculus.Compactness
