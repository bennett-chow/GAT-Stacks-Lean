/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.GlobalHermitianCurvature.Support.PowerCurvature
import RicciFlow.Analysis.Complex.GlobalHermitianCurvature.Support.GenuineModels

/-! Native model identities used by the complete genuine curvature consumers. -/
noncomputable section
open Bundle Set Manifold DifferentialGeometry ComplexManifold
open scoped TensorProduct ContDiff Manifold Topology BigOperators
open DifferentialGeometry.ComplexDifferential
open GlobalHermitianTensorPower GlobalHermitianTensorMetric
open DifferentialGeometry.ComplexDifferential.GlobalHermitianSectionCapacity
open HermitianCurvatureGeometry HermitianCurvatureModels
namespace HermitianCurvatureCandidates
universe uE uM

/-- A scalar holomorphic function is a section of the original trivial line. -/
theorem trivial_section_smooth {n : ℕ} {s : Model n → ℂ}
    (hs : ContDiff ℂ ∞ s) :
    ContMDiff 𝓘(ℂ, Model n) ((𝓘(ℂ, Model n)).prod 𝓘(ℂ, ℂ)) ∞
      (fun z => TotalSpace.mk' ℂ (E := Bundle.Trivial (Model n) ℂ) z (s z)) := by
  intro z
  rw [contMDiffAt_section]
  simpa using hs.contMDiff.contMDiffAt

/-- The whole frame law on a model is literal ddC, with no model-change factor. -/
theorem model_frame_curvature {n : ℕ}
    (h : LineMetric (E := Model n) (V := Bundle.Trivial (Model n) ℂ))
    (R : DifferentialForm 𝓘(ℝ, Model n) (Model n) 2) (hR : FrameLaw h R)
    {s : Model n → ℂ} (hs : ContDiff ℂ ∞ s) (hn : ∀ z, s z ≠ 0) (z : Model n) :
    R z = ddC (fun y => -Real.log (h.inner y (s y) (s y))) z := by
  have he := hR n Set.univ isOpen_univ id contMDiffOn_id s
    (trivial_section_smooth hs).contMDiffOn (fun y _ => hn y) z (mem_univ z)
  simpa only [id_eq, mfderiv_id, ContinuousAlternatingMap.compContinuousLinearMap_id] using he

/-- A genuine smooth exponential metric has exactly the ddC of its original potential. -/
theorem expMetric_curvature {n : ℕ} (ψ : Model n → ℝ)
    (hψ : ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) ∞ ψ) :
    ∃ R : DifferentialForm 𝓘(ℝ, Model n) (Model n) 2,
      CurvatureLaw (expWeightedLineMetric ψ hψ) R ∧ ∀ z, R z = ddC ψ z := by
  obtain ⟨R, hR, _⟩ := canonical_contract_restricted (E := Model n) (F := ℂ)
    (V := Bundle.Trivial (Model n) ℂ) (by simp) (expWeightedLineMetric ψ hψ)
    (expWeightedLineMetric_hermitian ψ hψ)
  refine ⟨R, hR, ?_⟩
  intro z
  have he := model_frame_curvature _ R hR.1 (contDiff_const (c := (1 : ℂ)))
    (fun _ => one_ne_zero) z
  have hw : (fun y => -Real.log ((expWeightedLineMetric ψ hψ).inner y (1 : ℂ) 1)) = ψ := by
    funext y
    simp only [expWeightedLineMetric_inner, star_one, mul_one, Complex.one_re, Real.log_exp,
      neg_neg]
  rw [hw] at he
  exact he

/-- The full conjugate-first pairing of an exponential metric is its genuine scalar weight. -/
theorem expMetric_pair {n : ℕ} (ψ : Model n → ℝ)
    (hψ : ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) ∞ ψ) (z : Model n) (v w : ℂ) :
    complexPair ((expWeightedLineMetric ψ hψ).inner z) v w =
      (Real.exp (-ψ z) : ℂ) * (star v * w) := by
  rw [complexPair_coordinate (expWeightedLineMetric ψ hψ)
    (expWeightedLineMetric_hermitian ψ hψ) z (LinearEquiv.refl ℂ ℂ)]
  simp [expWeightedLineMetric_inner]

/-- The original affine Gaussian potential has the expected full two-form. -/
theorem ddC_affine_gaussian (a b : ℝ) (z : Z) :
    ddC (fun y => a * q y + b) z = a • ddC q z := by
  have ha : ContDiffOn ℝ ∞ (a • q) Set.univ :=
    q_smooth.contDiff.contDiffOn.const_smul a
  have hb : ContDiffOn ℝ ∞ (fun _ : Z => b) Set.univ := contDiffOn_const
  have he := ddC_add isOpen_univ ha hb (mem_univ z)
  rw [ddC_smul, ddC_const, add_zero] at he
  exact he

/-- Any form satisfying the actual frame law has the displayed affine Gaussian value. -/
theorem weightMetric_curvature_value (a b : ℝ)
    (R : DifferentialForm 𝓘(ℝ, Z) Z 2) (hR : FrameLaw (weightMetric a b) R) (z : Z) :
    R z = a • ddC q z := by
  have he := model_frame_curvature _ R hR (contDiff_const (c := (1 : ℂ)))
    (fun _ => one_ne_zero) z
  have hw : (fun y => -Real.log ((weightMetric a b).inner y (1 : ℂ) 1)) =
      fun y => a * q y + b := by
    funext y
    simp only [weightMetric, expWeightedLineMetric_inner, star_one, mul_one, Complex.one_re,
      Real.log_exp, neg_neg]
  rw [hw, ddC_affine_gaussian] at he
  exact he

/-- The Gaussian consumer includes nonzero curvature and a varying exponential frame. -/
theorem gaussian_model : HermitianLineCurvatureOriginal.GaussianModel := by
  obtain ⟨R, hR, he⟩ := expMetric_curvature (fun z : Z => 1 * q z + 0)
    ((contDiff_const.mul q_smooth.contDiff).add contDiff_const).contMDiff
  have hr (z : Z) : R z = ddC q z := by simpa only [one_mul, add_zero] using he z
  refine ⟨R, hR, hr, ?_, ?_, ?_⟩
  · intro z v
    rw [hr]
    exact ddC_norm_sq z v
  · intro z v hv
    have hval : R z ![v, complexJ 1 v] = 2 * ‖v‖^2 :=
      (congrArg (fun A : RealForm 1 2 => A ![v, complexJ 1 v]) (hr z)).trans
        (ddC_norm_sq z v)
    rw [hval]
    positivity
  · intro z
    exact (model_frame_curvature (weightMetric 1 0) R hR.1
      (Complex.contDiff_exp.comp (contDiff_piLp_apply 2)) (fun y => Complex.exp_ne_zero _) z).symm

/-- A nonempty zero-dimensional base retains its nonzero line metric. -/
theorem zero_dimension_model : HermitianLineCurvatureOriginal.ZeroDimensionModel := by
  let h := flatLineMetric (E := Model 0) (M := Model 0)
  obtain ⟨R, hR, _⟩ := canonical_contract_restricted (E := Model 0) (F := ℂ)
    (V := Bundle.Trivial (Model 0) ℂ) (by simp) h flatLineMetric_hermitian
  have he : R = 0 := by
    apply ContMDiffSection.ext
    intro x
    apply ContinuousAlternatingMap.ext
    intro v
    have hv : v = 0 := by
      funext i
      change (v i : Model 0) = 0
      exact @Subsingleton.elim (Model 0) inferInstance (v i) 0
    rw [hv]
    simp
  refine ⟨?_, ?_⟩
  · simpa only [he] using hR
  · intro x
    change inner ℝ (2 : ℂ) 2 = 4
    norm_num [model_real_inner]

/-- An empty base remains empty for every independent complex model universe. -/
theorem empty_model : HermitianLineCurvatureOriginal.EmptyModel.{uE,uM} := by
  intro E _ _ _ _ _
  let : ChartedSpace E PEmpty.{uM+1} := ChartedSpace.empty E PEmpty.{uM+1}
  refine ⟨?_, ?_, ?_⟩
  · intro n U hU a ha s hs hn z hz
    exact PEmpty.elim (a z)
  · apply ContMDiffSection.ext
    intro x
    exact PEmpty.elim x
  · intro x
    exact PEmpty.elim x
end HermitianCurvatureCandidates
