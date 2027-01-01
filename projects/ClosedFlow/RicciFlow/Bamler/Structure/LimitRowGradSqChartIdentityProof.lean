/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowGradSqFormulaC1Proof
import RicciFlow.Bamler.Structure.SliceJetGradSqAtomRowC1Proof

/-! # (G-2b-1): the `|∇f|²` read is the chart formula (job J517)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: `eq_q_infty_idenitities` (l.5753), at the
row level; Bamler II, arXiv:2008.09298v2, Theorem 9.31 (`Thm_smooth_convergence`).

Target: (G-2b-1) `LimitRowGradSqChartIdentityStatement` (`LimitRowGradSqChartReadC1Proof.lean`).

Proof. Fix a chart point `q = (σ, z)` where the read `Ψ = lrstRead ψ p c c'` is smooth, `T + σ`
lies in the open slab of the row and the pulled back metric `b = Ψ(σ, ·)^* g(T + σ)` is positive
definite at `z`; let `x = Ψ(σ, z)`, `L = dΨ(σ, ·)_z` and `f = -log K(p, T; ·, T + σ) - C(σ)`.

* `L` is injective (`b > 0`), hence onto (`c.dim = dim E`), so `∇f = L w₀`;
* `f ∘ Ψ(σ, ·) = -log Φ(σ, ·) - C(σ)`, `Φ = lrphKernelRead`, so the chain rule gives
  `d_x f (L v) = -DΦ(q)(0, v) / Φ(q)`;
* with `G = coefficientGram b` and `ℓ_i = d_x f (L e_i) = b(w₀, e_i)`: `ℓ = G c`, `c` the
  coordinates of `w₀`, so `ℓᵀ G⁻¹ ℓ = cᵀ G c = b(w₀, w₀) = |∇f|²` (`lrgsi_dualSq_gram`);
* the formula is `(-Φ ℓ)ᵀ G⁻¹ (-Φ ℓ) / Φ² = ℓᵀ G⁻¹ ℓ`.

Pointwise: `lrgsi_read_eq_formula`. Setting: `D.exhausts` puts the chart image of `B̄(w, 3ε/2)`
into `D.domain k` and `D.chartLower` gives the coercivity there, eventually in `k`
(`limitRowGradSqChartIdentity`). Then (KJ-g′) holds unconditionally:
`limitRowGradSqChartAlgebra`.

No `NashRowStarCover`, `NashRowOriginalRadius*`, `Box216BridgeTransport`, CurvBall hypothesis,
`hessTensorAt`, all-`φ` or all-`Δ` hypothesis, and no `ℛ = ℛ*`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis (coefficientGramCLM coefficientGram)
open DifferentialGeometry.Geometry (pullbackMetricCoefficients pullbackMetricCoefficients_apply)
open DifferentialGeometry.Tensor.Coordinates (chartModelBasis)
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Geometry
open scoped Matrix Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

/-! ## Generic: the dual quadratic form of a Gram matrix -/

section Generic

/-- **The dual form through the Gram matrix.** For a symmetric positive definite bilinear form
`b` on `V` and `ν = b(w₀, ·)`, `ℓᵀ G⁻¹ ℓ = b(w₀, w₀)` with `G_{lm} = b(e_l, e_m)` and
`ℓ_i = ν(e_i)`, `e = chartModelBasis V`. -/
theorem lrgsi_dualSq_gram {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (b : V →L[ℝ] V →L[ℝ] ℝ) (hsymm : ∀ v w, b v w = b w v)
    (hpos : ∀ v, v ≠ 0 → 0 < b v v) (w₀ : V) (ν : V → ℝ) (hν : ∀ v, b w₀ v = ν v) :
    lrgsDualSq (coefficientGramCLM V b) (fun i => ν (chartModelBasis V i)) = b w₀ w₀ := by
  classical
  set e := chartModelBasis V with he
  set A : Matrix (Fin (Module.finrank ℝ V)) (Fin (Module.finrank ℝ V)) ℝ :=
    Matrix.of (coefficientGramCLM V b) with hA
  set c := e.equivFun w₀ with hc
  have hw₀ : e.equivFun.symm c = w₀ := by rw [hc, LinearEquiv.symm_apply_apply]
  have hℓ : (fun i => ν (e i)) = A *ᵥ c := by
    funext i
    rw [← hν, hsymm, ← hw₀]
    simp only [Module.Basis.equivFun_symm_apply, map_sum, map_smul, smul_eq_mul, Matrix.mulVec,
      dotProduct, hA, Matrix.of_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    have h : coefficientGramCLM V b i m = b (e i) (e m) := rfl
    rw [h]
    ring
  have hdet : IsUnit A.det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨y, hy0, hy⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have h1 := lrgsf_dot_gram b y
    rw [← hA, hy, dotProduct_zero] at h1
    have hne : e.equivFun.symm y ≠ 0 := by
      intro h
      apply hy0
      have h2 := congrArg e.equivFun h
      rwa [LinearEquiv.apply_symm_apply, map_zero] at h2
    exact (hpos _ hne).ne h1
  have hinv : A⁻¹ *ᵥ (A *ᵥ c) = c := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hdet, Matrix.one_mulVec]
  change (fun i => ν (e i)) ⬝ᵥ (A⁻¹ *ᵥ (fun i => ν (e i))) = b w₀ w₀
  rw [hℓ, hinv, dotProduct_comm, hA, lrgsf_dot_gram b c, hw₀]

/-- **The dual form is quadratic.** -/
theorem lrgsi_dualSq_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (G : ι → ι → ℝ) (ℓ : ι → ℝ)
    (s : ℝ) : lrgsDualSq G (fun i => s * ℓ i) = s ^ 2 * lrgsDualSq G ℓ := by
  have h : (fun i => s * ℓ i) = s • ℓ := rfl
  rw [lrgsDualSq, lrgsDualSq, h, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul]
  ring

end Generic

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The pointwise identity -/

/-- **The `|∇f|²` read equals the chart formula at a chart point** where the space-time read is
smooth, the row time is in the open slab and the pulled back metric is positive definite. -/
theorem lrgsi_read_eq_formula {Y : ℝ} (Z₀ : LimitRow.{u} E Y) {I : Set ℝ}
    {F : MetricFlow.{u} I} (ψ : F.SpaceTime → Z₀.M) (c : F.RegularChart)
    (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim)))
    (hdim : c.dim = Module.finrank ℝ E) {q : ℝ × EuclideanSpace ℝ (Fin c.dim)}
    (hqt : q.1 ∈ interior c.times)
    (hΨ : ContMDiffAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin c.dim)) 𝓘(ℝ, E) ∞
      (lrstRead ψ Z₀.p c c') q)
    (htime : Z₀.T + q.1 ∈ Ioo (splittingStart Z₀.T Z₀.tolerance 1) Z₀.T)
    (hpos : ∀ v : EuclideanSpace ℝ (Fin c.dim), v ≠ 0 →
      0 < pullbackMetricCoefficients (Z₀.S.base.metric (Z₀.T + q.1))
        (lrstSliceRead ψ c c' q.1 (interior_subset hqt)) q.2 v v) :
    lrgsAtomRead Z₀ (sliceJetGradSqAtom Y Z₀) ψ c c' q = lrgsGradSqFormula Z₀ ψ c c' q := by
  classical
  have hσ : q.1 ∈ c.times := interior_subset hqt
  set g := Z₀.S.base.metric (Z₀.T + q.1) with hg
  set Ψσ := lrstSliceRead ψ c c' q.1 hσ with hΨσdef
  set x := Ψσ q.2 with hx
  set f := kernelPotential Z₀.S.base.metric Z₀.K (Z₀.T + q.1) Z₀.T Z₀.p with hfdef
  set Φ := lrphKernelRead Z₀ ψ c c' with hΦdef
  set b := pullbackMetricCoefficients g Ψσ q.2 with hbdef
  obtain ⟨L, hL⟩ : ∃ L : EuclideanSpace ℝ (Fin c.dim) →L[ℝ] E,
      ∀ v, L v = mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin c.dim)) 𝓘(ℝ, E) Ψσ q.2 v :=
    ⟨mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin c.dim)) 𝓘(ℝ, E) Ψσ q.2, fun _ => rfl⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : EuclideanSpace ℝ (Fin c.dim) → ℝ,
      ∀ v, μ v = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x (L v) :=
    ⟨fun v => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x (L v), fun _ => rfl⟩
  have hb : ∀ v w, b v w = g.inner x (L v) (L w) := by
    intro v w
    rw [hbdef, pullbackMetricCoefficients_apply, hL, hL]
  have hread : lrstRead ψ Z₀.p c c' q = x := by
    simp only [lrstRead, hσ, ↓reduceDIte, hx, hΨσdef]
  have hΦq : Φ q = Z₀.K Z₀.p Z₀.T x (Z₀.T + q.1) := by
    simp only [hΦdef, lrphKernelRead, hσ, ↓reduceDIte, hx, hΨσdef]
  have hKpos : 0 < Φ q := by
    rw [hΦq]
    exact Z₀.heatKernel.positive (Z₀.T + q.1) Z₀.T htime.1.le htime.2 le_rfl Z₀.p x
  -- the kernel read is smooth at `q`
  have hKs : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (fun s : ℝ × Z₀.M => Z₀.K Z₀.p Z₀.T s.2 s.1) (Z₀.T + q.1, lrstRead ψ Z₀.p c c' q) :=
    (Z₀.heatKernel.smooth.contMDiffOn_fixed_pole le_rfl Z₀.p).contMDiffAt
      (prod_mem_nhds (Ico_mem_nhds htime.1 htime.2) univ_mem)
  have h1 : ContMDiffAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin c.dim)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
      (fun q' : ℝ × EuclideanSpace ℝ (Fin c.dim) =>
        (Z₀.T + q'.1, lrstRead ψ Z₀.p c c' q')) q :=
    (contDiff_const.add contDiff_fst).contMDiff.contMDiffAt.prodMk hΨ
  have hΦc : ContDiffAt ℝ ∞ Φ q := by
    refine (contMDiffAt_iff_contDiffAt.1 (hKs.comp q h1)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_interior.preimage continuous_fst).mem_nhds hqt] with q' hq'
    have h1 : q'.1 ∈ c.times := interior_subset hq'
    simp only [hΦdef, lrphKernelRead, lrstRead, h1, ↓reduceDIte, Function.comp_apply]
  have hΦd : HasFDerivAt Φ (fderiv ℝ Φ q) q := (hΦc.differentiableAt (by simp)).hasFDerivAt
  have hslice : HasFDerivAt (fun z' : EuclideanSpace ℝ (Fin c.dim) => Φ (q.1, z'))
      ((fderiv ℝ Φ q).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin c.dim)))) q.2 := by
    have hΦd' : HasFDerivAt Φ (fderiv ℝ Φ q) (q.1, q.2) := hΦd
    exact hΦd'.comp q.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) q.1 q.2)
  set C₀ : ℝ := (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * (Z₀.T - (Z₀.T + q.1)))
    with hC₀
  have hlog : HasFDerivAt (fun z' : EuclideanSpace ℝ (Fin c.dim) => -Real.log (Φ (q.1, z')) - C₀)
      (-((Φ q)⁻¹ • (fderiv ℝ Φ q).comp
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin c.dim))))) q.2 :=
    (hslice.log hKpos.ne').neg.sub_const C₀
  have hcomp : f ∘ Ψσ = fun z' : EuclideanSpace ℝ (Fin c.dim) => -Real.log (Φ (q.1, z')) - C₀ := by
    funext z'
    simp only [Function.comp_apply, hfdef, kernelPotential, hΦdef, lrphKernelRead, hσ,
      ↓reduceDIte, hΨσdef, hC₀]
  -- the slices are differentiable
  have hfJ : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (fun r : ℝ × Z₀.M => kernelPotential Z₀.S.base.metric Z₀.K r.1 Z₀.T Z₀.p r.2)
      (Z₀.T + q.1, x) :=
    Z₀.potential_joint_contMDiffOn.contMDiffAt
      (prod_mem_nhds (isOpen_Ioo.mem_nhds htime) univ_mem)
  have hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x :=
    (hfJ.comp x (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
  have hΨσ : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin c.dim)) 𝓘(ℝ, E) Ψσ q.2 := by
    have h2 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin c.dim))
        𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin c.dim)) ∞
        (fun z' : EuclideanSpace ℝ (Fin c.dim) => (q.1, z')) q.2 :=
      (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffAt
    have h3 := (hΨ.comp q.2 h2).mdifferentiableAt (by simp)
    have h4 : lrstRead ψ Z₀.p c c' ∘ (fun z' : EuclideanSpace ℝ (Fin c.dim) => (q.1, z')) = Ψσ :=
      lrstRead_slice_eq ψ Z₀.p c c' hσ
    rwa [h4] at h3
  -- the chain rule
  have hchain : ∀ v, μ v = -((Φ q)⁻¹ * fderiv ℝ Φ q ((0 : ℝ), v)) := by
    intro v
    have e1 := mfderiv_comp_apply q.2 hf hΨσ v
    have hm : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin c.dim)) 𝓘(ℝ, ℝ) (f ∘ Ψσ) q.2 =
        -((Φ q)⁻¹ • (fderiv ℝ Φ q).comp
          (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin c.dim)))) := by
      rw [hcomp]
      exact hlog.hasMFDerivAt.mfderiv
    have hD : (-((Φ q)⁻¹ • (fderiv ℝ Φ q).comp
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin c.dim))))) v =
        -((Φ q)⁻¹ * fderiv ℝ Φ q ((0 : ℝ), v)) := by
      simp
    rw [hμ, hL]
    exact e1.symm.trans ((congrArg (fun T => T v) hm).trans hD)
  have hpart : (fun i => fderiv ℝ Φ q ((0 : ℝ), chartModelBasis (EuclideanSpace ℝ (Fin c.dim)) i)) =
      fun i => -(Φ q) * μ (chartModelBasis (EuclideanSpace ℝ (Fin c.dim)) i) := by
    funext i
    rw [hchain]
    field_simp
  -- the Gram matrix
  have hG : lrsChartGram Z₀.S.base.metric Z₀.T (lrstRead ψ Z₀.p c c') q =
      coefficientGramCLM (EuclideanSpace ℝ (Fin c.dim)) b := by
    change coefficientGram (pullbackMetricCoefficients (Z₀.S.base.metric (Z₀.T + q.1))
      (fun z => lrstRead ψ Z₀.p c c' (q.1, z))) q.2 = _
    rw [lrstRead_slice_eq _ _ c c' hσ]
    rfl
  -- `L` is onto
  have hLinj : Function.Injective L := by
    rw [← ContinuousLinearMap.coe_coe, ← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    by_contra hne
    have h := hpos v hne
    have h0 : b v v = 0 := by
      rw [hb, show L v = 0 from hv]
      change g.inner x (0 : TangentSpace 𝓘(ℝ, E) x) (0 : TangentSpace 𝓘(ℝ, E) x) = 0
      simp
    rw [hbdef] at h0
    linarith
  have hLsurj : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (L : EuclideanSpace ℝ (Fin c.dim) →ₗ[ℝ] E))
      (by rw [finrank_euclideanSpace_fin, hdim])).1 hLinj
  obtain ⟨w₀, hw₀⟩ := hLsurj (gradFun (I := 𝓘(ℝ, E)) g f x)
  have hbw : ∀ v, b w₀ v = μ v := by
    intro v
    rw [hb, hμ, hw₀]
    exact inner_gradFun g f x (L v)
  have hsymm : ∀ v w, b v w = b w v := by
    intro v w
    rw [hb, hb]
    exact g.symm _ _ _
  have hpos' : ∀ v, v ≠ 0 → 0 < b v v := fun v hv => by
    rw [hbdef]
    exact hpos v hv
  have hdual := lrgsi_dualSq_gram b hsymm hpos' w₀ μ hbw
  -- assemble
  have hlhs : lrgsAtomRead Z₀ (sliceJetGradSqAtom Y Z₀) ψ c c' q = b w₀ w₀ := by
    change normGradSqFun g f (lrstRead ψ Z₀.p c c' q) = _
    rw [hread, normGradSqFun_def, hb, hw₀]
  rw [hlhs, lrgsGradSqFormula, hG, hpart, lrgsi_dualSq_mul, hdual]
  have hΦ2 : Φ q ^ 2 ≠ 0 := pow_ne_zero 2 hKpos.ne'
  change b w₀ w₀ = (-Φ q) ^ 2 * b w₀ w₀ / Φ q ^ 2
  rw [neg_sq, mul_comm, mul_div_assoc, div_self hΦ2, mul_one]

/-! ## (G-2b-1) and (KJ-g′) -/

/-- **(G-2b-1) holds: the `|∇f|²` read is the chart formula near `B̄(w, ε)`**
(`LimitRowGradSqChartIdentityStatement`). Eventually in `k`, the chart image of `B̄(w, 3ε/2)` lies
in `D.domain k` (`D.exhausts`), where the read is smooth and the row time is in the open slab
(`lrhcgD_region_setup`), and the pulled back metrics are coercive there (`D.chartLower`); on the
open ball `B(w, 3ε/2) ⊇ B̄(w, ε)` the pointwise identity `lrgsi_read_eq_formula` applies. -/
theorem limitRowGradSqChartIdentity : LimitRowGradSqChartIdentityStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ M a hlt hS hI hIn hcompat D c c' hc' w ε hε hball
  classical
  set Star := limitRowStar Z φ R C M a hI hIn hcompat with hStar
  set Kb : Set (ℝ × EuclideanSpace ℝ (Fin c.dim)) := Metric.closedBall w (3 * ε / 2) with hKb
  have hKbc : IsCompact Kb := isCompact_closedBall w _
  have hKbs : Kb ⊆ lrstChartRegion₀ c c' Star :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  have hw : w ∈ lrstChartRegion₀ c c' Star := hball (Metric.mem_ball_self (by linarith))
  have hwt : w.1 ∈ c.times := interior_subset hw.1
  set d₀ := c.toSpaceTime (c'.symm w.2, ⟨w.1, hwt⟩) with hd₀
  set Lr := lrstRead (fun x : R.flow.SpaceTime => x) d₀ c c' '' Kb with hLrdef
  have hrc : ContinuousOn (lrstRead (fun x : R.flow.SpaceTime => x) d₀ c c') Kb :=
    (continuousOn_lrstRead_id c c' d₀).mono fun q hq =>
      ⟨interior_subset (hKbs hq).1, (hKbs hq).2.1⟩
  have hLrc : IsCompact Lr := hKbc.image_of_continuousOn hrc
  have hLrs : Lr ⊆ Star := by
    rintro _ ⟨q, hq, rfl⟩
    exact ((mem_lrstChartRegion₀_iff c c' d₀ _ q).1 (hKbs hq)).2.2
  obtain ⟨k₁, hk₁⟩ := eventually_atTop.1 (D.exhausts Lr hLrc hLrs)
  obtain ⟨lam, hlam, k₂, hlower⟩ := D.chartLower c hc' w hε hball
  have hdim : c.dim = Module.finrank ℝ E := D.dim_eq c (c'.symm w.2, ⟨w.1, hwt⟩) (hw.2.2 hwt)
  filter_upwards [eventually_ge_atTop (max (max k₁ k₂) M)] with k hk q hq
  have hk1 : k₁ ≤ k := (le_max_left _ _).trans ((le_max_left _ _).trans hk)
  have hk2 : k₂ ≤ k := (le_max_right _ _).trans ((le_max_left _ _).trans hk)
  have hkM : M ≤ k := (le_max_right _ _).trans hk
  have hst : (Z (φ k)).shiftStart < a := by
    have h := hlt (k - M)
    rwa [Nat.sub_add_cancel hkM] at h
  have hball' : Metric.ball w (3 * ε / 2) ∈ 𝓝 q :=
    Metric.isOpen_ball.mem_nhds (Metric.closedBall_subset_ball (by linarith) hq)
  filter_upwards [hball'] with q' hq'
  have hq'K : q' ∈ Kb := Metric.ball_subset_closedBall hq'
  have hreg : q' ∈ lrstChartRegion₀ c c' (D.domain k) :=
    (mem_lrstChartRegion₀_iff c c' d₀ _ q').2
      ⟨(hKbs hq'K).1, (hKbs hq'K).2.1, hk₁ k hk1 ⟨q', hq'K, rfl⟩⟩
  obtain ⟨hΨ, htime⟩ := lrhcgD_region_setup D.toPrimeOfId.toMaps c hc' k hst hreg
  refine lrgsi_read_eq_formula (Z (φ k)) (D.map k) c c' hdim (hKbs hq'K).1 hΨ htime ?_
  intro v hv
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  exact lt_of_lt_of_le (mul_pos hlam (pow_pos hv' 2))
    (hlower k hk2 q' hq'K (interior_subset (hKbs hq'K).1) v)

/-- **(KJ-g′) holds unconditionally** (`LimitRowGradSqChartAlgebraStatement`): (G-2b) from
(G-2b-1) (`limitRowGradSqChartIdentity`) and the proved (G-2b-2) (`limitRowGradSqFormulaC1`),
then (G-1) and (G-2s) (`limitRowGradSqChartAlgebra_of_readChild`). -/
theorem limitRowGradSqChartAlgebra : LimitRowGradSqChartAlgebraStatement.{u} E :=
  limitRowGradSqChartAlgebra_of_readChild
    (limitRowGradSqChartReadC1_of_identity limitRowGradSqChartIdentity)

end RicciFlow.Bamler.Structure
