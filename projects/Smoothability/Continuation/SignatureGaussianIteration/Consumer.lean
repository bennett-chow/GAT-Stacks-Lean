import Continuation.SignatureGaussianIteration.All
import Continuation.DiracNormalPhase.Gradient
import Continuation.DiracGaussianDecay.PhasePositivity
/-! Consumers at zero time and on genuine original normal neighborhoods. -/
noncomputable section
open Bundle Set TauCeti.Manifold DifferentialGeometry Smoothability
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private theorem phase_inner (g : SmoothRiemannianMetric I M) (p : M)
    (W : Set (TangentSpace I p)) :
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    IsNormalDomain I M p W → ∀ q ∈ riemannianExp I M p '' W,
      g.inner q (mgradient I (normalPhase p W) q) (mgradient I (normalPhase p W) q) =
        2 * normalPhase p W q := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  dsimp only
  intro hW q hq
  change inner ℝ (mgradient I (normalPhase p W) q) (mgradient I (normalPhase p W) q) = _
  rw [real_inner_self_eq_norm_sq]
  exact norm_mgradient_normalPhase_sq hW hq

private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x
private local instance : FiniteDimensional ℝ (E [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

-- The nonsingular extension has the correct value at time zero for every iterate.
example (g : SmoothRiemannianMetric I M) (φ : M → ℝ)
    (σ : ∀ x, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (j : ℕ) (q : M) :
    (((eikonalGaussianConnLap g ((LeviCivita g).alternating 2)
      (metricTwoFormCurvaturePotential g) φ 0)^[j]) σ) q = (φ q / 2) ^ j • σ q := by
  induction j with
  | zero => simp
  | succ j ih =>
    simp only [Function.iterate_succ_apply', eikonalGaussianConnLap, zero_smul, zero_div, zero_sub,
      zero_mul, neg_zero, add_zero, zero_add, ih, smul_smul, pow_succ']

-- All graph powers through order two have their exact t^8, t^4 and t^0 squared bounds.
example (g : SmoothRiemannianMetric I M) (p : M) (W : Set (TangentSpace I p))
    (hdim : Module.finrank ℝ E = 4) :
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    IsNormalDomain I M p W → ∀ K : Set M, IsCompact K →
    K ⊆ riemannianExp I M p '' W →
    ∀ σ : ℝ → ∀ x, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ,
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
        (fun z => TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ)
          (E := fun x => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) z.2 (σ z.1 z.2))
        (Ioo (-1 : ℝ) 2 ×ˢ (riemannianExp I M p '' W)) →
      let L := fun ψ x => rawBundleConnLap g ((LeviCivita g).alternating 2) ψ x -
        metricTwoFormCurvaturePotential g x (ψ x)
      ∃ A ≥ 0, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ q ∈ K, ∀ j ≤ 2,
        let v := ((L^[j]) (fun x => -((4 * Real.pi * t) ^ (-2 : ℝ) * t ^ 6) •
          (Real.exp (-normalPhase p W x / (2 * t)) • σ t x))) q
        (twoFormMetricData g q).inner v v ≤ A * t ^ (8 - 4 * j) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  dsimp only
  intro hW K hK hKW σ hσ
  have hU : IsOpen (Ioo (-1 : ℝ) 2 ×ˢ (riemannianExp I M p '' W)) :=
    isOpen_Ioo.prod hW.isOpen_image
  have hphase : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × M => normalPhase p W z.2)
      (Ioo (-1 : ℝ) 2 ×ˢ (riemannianExp I M p '' W)) :=
    (contMDiffOn_normalPhase hW).comp contMDiffOn_snd (fun _ hz => hz.2)
  have htime : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × M => z.1) (Ioo (-1 : ℝ) 2 ×ˢ (riemannianExp I M p '' W)) :=
    contMDiffOn_fst
  have hsub : Icc (0 : ℝ) 1 ×ˢ K ⊆ Ioo (-1 : ℝ) 2 ×ˢ (riemannianExp I M p '' W) := by
    intro z hz
    exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, hKW hz.2⟩
  obtain ⟨A, hA, hbound⟩ := exists_compact_bound_iterate_twoFormHeatOperator_gaussian_monomial
    g hU (e := fun _ => normalPhase p W) (τ := id) hphase htime hσ
    (isCompact_Icc.prod hK) hsub 2 (fun z hz => phase_inner g p W hW z.2 hz.2)
  refine ⟨A, hA, fun t ht q hq j hj => ?_⟩
  have h := hbound 6 (t, q) ⟨⟨ht.1.le, ht.2⟩, hq⟩ ht.1 j hj
  dsimp only [id_eq] at h ⊢
  rw [hdim] at h
  norm_num only [Nat.cast_ofNat] at h
  have hp : t ^ (8 - 4 * (j : ℝ)) = t ^ (8 - 4 * j) := by
    rw [← Real.rpow_natCast]
    congr 1
    rw [Nat.cast_sub (show 4 * j ≤ 8 by omega)]
    push_cast
    rfl
  rw [hp] at h
  have he : Real.exp (-normalPhase p W q / t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (normalPhase_nonneg p W q)) ht.1.le)
  exact h.trans (mul_le_of_le_one_right (mul_nonneg hA (pow_nonneg ht.1.le _)) he)

-- The same original graph powers decay at every real order on a compact set off center.
example (g : SmoothRiemannianMetric I M) (p : M) (W : Set (TangentSpace I p))
    (hdim : Module.finrank ℝ E = 4) (b : ℝ) :
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    IsNormalDomain I M p W → ∀ K : Set M, IsCompact K →
    K ⊆ riemannianExp I M p '' W → (∀ q ∈ K, q ≠ p) →
    ∀ σ : ℝ → ∀ x, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ,
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
        (fun z => TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ)
          (E := fun x => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) z.2 (σ z.1 z.2))
        (Ioo (-1 : ℝ) 2 ×ˢ (riemannianExp I M p '' W)) →
      let L := fun ψ x => rawBundleConnLap g ((LeviCivita g).alternating 2) ψ x -
        metricTwoFormCurvaturePotential g x (ψ x)
      ∃ A ≥ 0, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ q ∈ K, ∀ j ≤ 2,
        let v := ((L^[j]) (fun x => -((4 * Real.pi * t) ^ (-2 : ℝ) * t ^ 6) •
          (Real.exp (-normalPhase p W x / (2 * t)) • σ t x))) q
        (twoFormMetricData g q).inner v v ≤ A * t ^ b := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  dsimp only
  intro hW K hK hKW hsep σ hσ
  have hU : IsOpen (Ioo (-1 : ℝ) 2 ×ˢ (riemannianExp I M p '' W)) :=
    isOpen_Ioo.prod hW.isOpen_image
  have hphase : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × M => normalPhase p W z.2)
      (Ioo (-1 : ℝ) 2 ×ˢ (riemannianExp I M p '' W)) :=
    (contMDiffOn_normalPhase hW).comp contMDiffOn_snd (fun _ hz => hz.2)
  have htime : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × M => z.1) (Ioo (-1 : ℝ) 2 ×ˢ (riemannianExp I M p '' W)) :=
    contMDiffOn_fst
  have hsub : Icc (0 : ℝ) 1 ×ˢ K ⊆ Ioo (-1 : ℝ) 2 ×ˢ (riemannianExp I M p '' W) := by
    intro z hz
    exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, hKW hz.2⟩
  have hpos : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ K, 0 < normalPhase p W z.2 :=
    fun z hz => (normalPhase_pos_iff hW (hKW hz.2)).mpr (hsep z.2 hz.2)
  obtain ⟨A, hA, hbound⟩ :=
    exists_compact_bound_iterate_twoFormHeatOperator_monomial_offDiagonal
      g hU (e := fun _ => normalPhase p W) (τ := id) hphase htime hσ
      (isCompact_Icc.prod hK) hsub hpos 6 2 b 1
      (fun z hz => phase_inner g p W hW z.2 hz.2)
  refine ⟨A, hA, fun t ht q hq j hj => ?_⟩
  have h := hbound (t, q) ⟨⟨ht.1.le, ht.2⟩, hq⟩ ht j hj
  dsimp only [id_eq] at h ⊢
  rw [hdim] at h
  norm_num only [Nat.cast_ofNat] at h
  exact h

end IndexTheory
