import IndexTheory.Connection.GaussianConnectionRegularity

/-! # Iterated Gaussian conjugation on an open manifold domain -/
noncomputable section
open Bundle Manifold DifferentialGeometry Set Filter
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
private local instance : IsManifold I 1 M := IsManifold.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)

private theorem conjugate_smooth_on
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    [hc : CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (K : ∀ x, V x →L[ℝ] V x)
    (hK : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x => (⟨x, K x⟩ : TotalSpace (F →L[ℝ] F) (fun y => V y →L[ℝ] V y))))
    {U : Set M} (hU : IsOpen U) {e : M → ℝ} {σ : ∀ x, V x}
    (he : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ e U)
    (hσ : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞ (T% σ) U) (t : ℝ) :
    ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞ (T% (gaussianConjugatedConnLap g cov K e t σ)) U := by
  have heP : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × M => e z.2) (univ ×ˢ U) :=
    he.comp contMDiffOn_snd (fun _ hz => hz.2)
  have hσP : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, F)) ∞
      (fun z : ℝ × M => (⟨z.2, σ z.2⟩ : TotalSpace F V)) (univ ×ˢ U) :=
    hσ.comp contMDiffOn_snd (fun _ hz => hz.2)
  have h := contMDiffOn_gaussianConjugatedConnLap_partial (IP := 𝓘(ℝ, ℝ))
    g cov K hK (isOpen_univ.prod hU) (e := fun _ => e) (τ := fun _ => t)
    heP contMDiff_const (σ := fun _ => σ) hσP
  exact h.comp ((contMDiffOn_const (c := (0 : ℝ))).prodMk contMDiffOn_id)
    (fun _ hx => ⟨mem_univ _, hx⟩)

omit [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I] in
private theorem generator_smooth_on
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    [hc : CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (K : ∀ x, V x →L[ℝ] V x)
    (hK : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x => (⟨x, K x⟩ : TotalSpace (F →L[ℝ] F) (fun y => V y →L[ℝ] V y))))
    {U : Set M} (hU : IsOpen U) {σ : ∀ x, V x}
    (hσ : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞ (T% σ) U) :
    ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
      (T% (fun x => rawBundleConnLap g cov σ x - K x (σ x))) U := by
  have hL := contMDiffOn_rawBundleConnLap g cov hc hU hσ
  have hp := hK.contMDiffOn.clm_bundle_apply hσ
  have hn := (contMDiffOn_const (c := (-1 : ℝ))).smul_bundle hp
  simpa only [neg_one_smul, sub_eq_add_neg] using hL.add_bundle hn

/-- Every power of the connection Laplacian with potential is conjugated by
the same rescaled Gaussian operator. The statement is local on an open domain,
and no commutation of the component differential operators is assumed. -/
theorem gaussianConjugatedConnLap_iterate_eq
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    [hc : CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (K : ∀ x, V x →L[ℝ] V x)
    (hK : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x => (⟨x, K x⟩ : TotalSpace (F →L[ℝ] F) (fun y => V y →L[ℝ] V y))))
    {U : Set M} (hU : IsOpen U) {e : M → ℝ} {σ : ∀ x, V x}
    (he : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ e U)
    (hσ : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞ (T% σ) U)
    {t : ℝ} (ht : t ≠ 0) (r : ℕ) {q : M} (hq : q ∈ U) :
    let L := fun s x => rawBundleConnLap g cov s x - K x (s x)
    t ^ (2 * r) • ((L^[r]) (fun y => Real.exp (-e y / (2 * t)) • σ y)) q =
      Real.exp (-e q / (2 * t)) • ((gaussianConjugatedConnLap g cov K e t)^[r]) σ q := by
  let L := fun s x => rawBundleConnLap g cov s x - K x (s x)
  let B := gaussianConjugatedConnLap g cov K e t
  let G := fun y => Real.exp (-e y / (2 * t))
  let w := fun y => G y • σ y
  have hG : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ G U :=
    Real.contDiff_exp.contMDiff.comp_contMDiffOn (he.neg.div_const (2 * t))
  have hw : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞ (T% w) U := hG.smul_bundle hσ
  have hLs (n : ℕ) : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞ (T% ((L^[n]) w)) U := by
    induction n with
    | zero => exact hw
    | succ n ih =>
      simpa only [Function.iterate_succ_apply', L] using generator_smooth_on g cov K hK hU ih
  have hBs (n : ℕ) : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞ (T% ((B^[n]) σ)) U := by
    induction n with
    | zero => exact hσ
    | succ n ih =>
      simpa only [Function.iterate_succ_apply', B] using conjugate_smooth_on g cov K hK hU he ih t
  change t ^ (2 * r) • ((L^[r]) w) q = G q • ((B^[r]) σ) q
  induction r generalizing q with
  | zero => simp [w]
  | succ r ih =>
    have heq : ∀ᶠ y in 𝓝 q, ((t ^ (2 * r)) • ((L^[r]) w)) y =
        G y • ((B^[r]) σ) y := by
      filter_upwards [hU.mem_nhds hq] with y hy
      exact ih hy
    have hleft : ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2
        (T% ((t ^ (2 * r)) • ((L^[r]) w))) q :=
      contMDiffAt_const.smul_section (((hLs r).contMDiffAt (hU.mem_nhds hq)).of_le (by simp))
    have hlap := rawBundleConnLap_congr_of_eventuallyEq g cov hc hleft heq
    have hL : L ((t ^ (2 * r)) • ((L^[r]) w)) q = L (fun y => G y • ((B^[r]) σ) y) q := by
      dsimp only [L]
      rw [hlap, show ((t ^ (2 * r)) • ((L^[r]) w)) q = G q • ((B^[r]) σ) q from ih hq]
    have hcst : L ((t ^ (2 * r)) • ((L^[r]) w)) q =
        t ^ (2 * r) • L ((L^[r]) w) q := by
      dsimp only [L]
      rw [rawBundleConnLap_const_smul_at g cov hc
        (((hLs r).contMDiffAt (hU.mem_nhds hq)).of_le (by simp))]
      simp only [Pi.smul_apply, map_smul, smul_sub]
      rfl
    have h := gaussianConjugatedConnLap_eq g cov K
      ((he.contMDiffAt (hU.mem_nhds hq)).of_le (by simp))
      (((hBs r).contMDiffAt (hU.mem_nhds hq)).of_le (by simp)) ht
    change t ^ 2 • L (fun y => G y • ((B^[r]) σ) y) q = G q • B ((B^[r]) σ) q at h
    rw [← hL, hcst, ← mul_smul, ← pow_add] at h
    simpa only [Function.iterate_succ_apply', show 2 * (r + 1) = 2 + 2 * r by omega] using h

end DifferentialGeometry.Geometry.Connection
