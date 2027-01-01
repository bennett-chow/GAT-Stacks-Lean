import Continuation.DiracGaussianIteration.Regularity
import Continuation.DiracLocalOperator.Locality

/-! Iterated Gaussian conjugation for the original spinor heat operator. -/

noncomputable section

open Bundle Set Filter TauCeti.Manifold
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology

namespace Smoothability.SpinSpinCCompatibility

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S" => Fin 4 → ℂ

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] (s : TangentSpinLift I M)

private local instance gaussianSpinorNorm (x : M) : NormedAddCommGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedAddCommGroup S)
private local instance gaussianSpinorSpace (x : M) : NormedSpace ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedSpace ℝ S)
private local instance gaussianSpinorBundle : FiberBundle S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas
private local instance gaussianSpinorVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
private local instance gaussianSpinorSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle

private theorem generator_smooth_on
    {U : Set M} (hU : IsOpen U) {σ : ∀ x, s.spinorCore.Fiber x}
    (hσ : ContMDiffOn I (I.prod 𝓘(ℝ, S)) ∞ (fun y => TotalSpace.mk' S y (σ y)) U) :
    ContMDiffOn I (I.prod 𝓘(ℝ, S)) ∞
      (fun x => TotalSpace.mk' S x (rawBundleConnLap (F := S) (V := s.spinorCore.Fiber)
        s.metric s.spinConnection σ x -
        s.spinCurvatureEndomorphism x (σ x))) U := by
  have hσP : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, S)) ∞
      (fun z : ℝ × M => TotalSpace.mk' S z.2 (σ z.2)) (univ ×ˢ U) :=
    hσ.comp contMDiffOn_snd (fun _ hz => hz.2)
  have h := contMDiffOn_originalRawConnectionLaplacian_partial (IP := 𝓘(ℝ, ℝ)) s
    (isOpen_univ.prod hU) (ψ := fun _ => σ) hσP
  have hraw : ContMDiffOn I (I.prod 𝓘(ℝ, S)) ∞
      (fun x => TotalSpace.mk' S x (rawBundleConnLap s.metric s.spinConnection σ x)) U :=
    h.comp ((contMDiffOn_const (c := (0 : ℝ))).prodMk contMDiffOn_id)
      (fun _ hx => ⟨mem_univ _, hx⟩)
  have hpot := s.contMDiff_spinCurvatureEndomorphism.contMDiffOn.clm_bundle_apply hσ
  have hneg := (contMDiffOn_const (c := (-1 : ℝ))).smul_totalSpace hpot
  simpa only [neg_one_smul, sub_eq_add_neg] using hraw.add_bundle hneg

private theorem conjugate_smooth_on
    {U : Set M} (hU : IsOpen U) {e : M → ℝ} {σ : ∀ x, s.spinorCore.Fiber x}
    (he : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ e U)
    (hσ : ContMDiffOn I (I.prod 𝓘(ℝ, S)) ∞ (fun y => TotalSpace.mk' S y (σ y)) U) (t : ℝ) :
    ContMDiffOn I (I.prod 𝓘(ℝ, S)) ∞
      (fun x => TotalSpace.mk' S x
        (eikonalGaussianConnLap s.metric s.spinConnection
          s.spinCurvatureEndomorphism e t σ x)) U := by
  have heP : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × M => e z.2) (univ ×ˢ U) :=
    he.comp contMDiffOn_snd (fun _ hz => hz.2)
  have hσP : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, S)) ∞
      (fun z : ℝ × M => TotalSpace.mk' S z.2 (σ z.2)) (univ ×ˢ U) :=
    hσ.comp contMDiffOn_snd (fun _ hz => hz.2)
  have h := contMDiffOn_originalEikonalGaussianConnLap_partial (IP := 𝓘(ℝ, ℝ)) s
    (isOpen_univ.prod hU) (e := fun _ => e) (τ := fun _ => t) heP contMDiffOn_const
    (σ := fun _ => σ) hσP
  exact h.comp ((contMDiffOn_const (c := (0 : ℝ))).prodMk contMDiffOn_id)
    (fun _ hx => ⟨mem_univ _, hx⟩)

/-- Every power of the original heat operator has the exact Gaussian rescaling on
an open eikonal domain. The same polynomial operator is composed in its original order. -/
theorem originalEikonalGaussianConnLap_iterate_eq
    {U : Set M} (hU : IsOpen U) {e : M → ℝ} {σ : ∀ x, s.spinorCore.Fiber x}
    (he : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ e U)
    (hσ : ContMDiffOn I (I.prod 𝓘(ℝ, S)) ∞ (fun y => TotalSpace.mk' S y (σ y)) U) :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    (∀ x ∈ U, inner ℝ (mgradient I e x) (mgradient I e x) = 2 * e x) →
    ∀ {t : ℝ}, t ≠ 0 → ∀ (r : ℕ) {q : M}, q ∈ U →
      let L := fun ψ x => rawBundleConnLap s.metric s.spinConnection ψ x -
        s.spinCurvatureEndomorphism x (ψ x)
      t ^ (2 * r) • ((L^[r]) (fun y => Real.exp (-e y / (2 * t)) • σ y)) q =
        Real.exp (-e q / (2 * t)) •
          ((eikonalGaussianConnLap s.metric s.spinConnection s.spinCurvatureEndomorphism
            e t)^[r]) σ q := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  dsimp only
  intro heik t ht r q hq
  let _ := s.spinConnection_contMDiff
  let L := fun ψ x => rawBundleConnLap s.metric s.spinConnection ψ x -
    s.spinCurvatureEndomorphism x (ψ x)
  let B := eikonalGaussianConnLap s.metric s.spinConnection s.spinCurvatureEndomorphism e t
  let G := fun y => Real.exp (-e y / (2 * t))
  let w := fun y => G y • σ y
  have hG : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ G U :=
    Real.contDiff_exp.contMDiff.comp_contMDiffOn (he.neg.div_const (2 * t))
  have hw : ContMDiffOn I (I.prod 𝓘(ℝ, S)) ∞
      (fun y => TotalSpace.mk' S y (w y)) U := hG.smul_totalSpace hσ
  have hLs (n : ℕ) : ContMDiffOn I (I.prod 𝓘(ℝ, S)) ∞
      (fun y => TotalSpace.mk' S y (((L^[n]) w) y)) U := by
    induction n with
    | zero => exact hw
    | succ n ih =>
      simpa only [Function.iterate_succ_apply', L] using! generator_smooth_on s hU ih
  have hBs (n : ℕ) : ContMDiffOn I (I.prod 𝓘(ℝ, S)) ∞
      (fun y => TotalSpace.mk' S y (((B^[n]) σ) y)) U := by
    induction n with
    | zero => exact hσ
    | succ n ih =>
      simpa only [Function.iterate_succ_apply', B] using! conjugate_smooth_on s hU he ih t
  change t ^ (2 * r) • ((L^[r]) w) q = G q • ((B^[r]) σ) q
  induction r generalizing q with
  | zero => simp [w]
  | succ r ih =>
    have heq : ∀ᶠ y in 𝓝 q, ((t ^ (2 * r)) • ((L^[r]) w)) y =
        G y • ((B^[r]) σ) y := by
      filter_upwards [hU.mem_nhds hq] with y hy
      exact ih hy
    have hleft : ContMDiffAt I (I.prod 𝓘(ℝ, S)) 2
        (fun y => TotalSpace.mk' S y (t ^ (2 * r) • ((L^[r]) w) y)) q :=
      contMDiffAt_const.smul_section (((hLs r).contMDiffAt (hU.mem_nhds hq)).of_le (by simp))
    have hlap := originalRawConnectionLaplacian_congr_of_eventuallyEq s _ _ q hleft heq
    have hL : L ((t ^ (2 * r)) • ((L^[r]) w)) q = L (fun y => G y • ((B^[r]) σ) y) q := by
      simpa only [L] using! congrArg₂
        (fun a b : s.spinorCore.Fiber q => a - s.spinCurvatureEndomorphism q b) hlap (ih hq)
    have hcst : L ((t ^ (2 * r)) • ((L^[r]) w)) q =
        t ^ (2 * r) • L ((L^[r]) w) q := by
      dsimp only [L]
      rw [rawBundleConnLap_const_smul_at s.metric s.spinConnection s.spinConnection_contMDiff
        (((hLs r).contMDiffAt (hU.mem_nhds hq)).of_le (by simp))]
      simp only [Pi.smul_apply, map_smul, smul_sub]
      rfl
    have h := eikonalGaussianConnLap_eq s.metric s.spinConnection s.spinCurvatureEndomorphism
      ((he.contMDiffAt (hU.mem_nhds hq)).of_le (by simp))
      (((hBs r).contMDiffAt (hU.mem_nhds hq)).of_le (by simp)) (heik q hq) ht
    change t ^ 2 • L (fun y => G y • ((B^[r]) σ) y) q = G q • B ((B^[r]) σ) q at h
    rw [← hL, hcst, ← mul_smul, ← pow_add] at h
    simpa only [Function.iterate_succ_apply', show 2 * (r + 1) = 2 + 2 * r by omega] using h

end Smoothability.SpinSpinCCompatibility
