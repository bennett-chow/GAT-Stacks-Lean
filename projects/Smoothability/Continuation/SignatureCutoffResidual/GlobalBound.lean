import Continuation.SignatureCutoffResidual.OffDiagonalTime
import Continuation.SignatureCutoffResidual.CutoffLocality
import Continuation.SignatureCutoffResidual.Support
import Continuation.SignatureResidualIteration.TimeBound
import Continuation.DiracResidualPolynomial.CoefficientScaling

/-! Combining local transport, off-diagonal decay and support into a global residual bound. -/
noncomputable section
open Bundle Set Filter TauCeti.Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Analysis.HeatEquation
open scoped Manifold ContDiff BigOperators Topology
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP 1 P]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x
private local instance : FiniteDimensional ℝ (E [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

/-- On a compact four-manifold, the order-six cutoff residual has uniform squared
bounds `t^8`, `t^4`, and `1` through the second original heat-operator power. The estimate
is derived from transport near a core, positive phase off that core, and cutoff support.
No residual, graph-norm or uniform positive-gap estimate is an input. -/
theorem exists_global_bound_iterate_cutoff_twoFormGaussianResidual
    (g : SmoothRiemannianMetric I M) (hdim : Module.finrank ℝ E = 4)
    {U V W : Set (P × M)} (hU : IsOpen U) (hV : IsOpen V) (hW : IsOpen W)
    (hVU : V ⊆ U) (hWV : closure W ⊆ V)
    {e : P → M → ℝ} {η : P × M → ℝ}
    (he : ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e) U)
    (hη : ContMDiff (IP.prod I) 𝓘(ℝ, ℝ) ∞ η)
    (hηsupp : tsupport η ⊆ U) (hηone : ∀ z ∈ V, η z = 1)
    {a : ℕ → P → ∀ x, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (ha : ∀ k ≤ 6, ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun z => TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ)
        (E := fun x => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) z.2 (a k z.1 z.2)) U)
    {C : Set P} (hC : IsCompact C)
    (hnonneg : ∀ p ∈ C, ∀ q, 0 ≤ e p q)
    (hpos : ∀ z : P × M, z.1 ∈ C → z ∈ tsupport η → z ∉ W → 0 < e z.1 z.2) :
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    (∀ z ∈ U, g.inner z.2 (mgradient I (e z.1) z.2) (mgradient I (e z.1) z.2) =
      2 * e z.1 z.2) →
    (∀ z ∈ V, ∀ k ≤ 6,
      ((LeviCivita g).alternating 2) (a k z.1) z.2 (mgradient I (e z.1) z.2) +
        ((k : ℝ) + (laplaceBeltrami I (e z.1) z.2 - Module.finrank ℝ E) / 2) •
          a k z.1 z.2 =
        match k with
        | 0 => 0
        | j + 1 => rawBundleConnLap g ((LeviCivita g).alternating 2) (a j z.1) z.2 -
          metricTwoFormCurvaturePotential g z.2 (a j z.1 z.2)) →
    let L := fun ψ x => rawBundleConnLap g ((LeviCivita g).alternating 2) ψ x -
      metricTwoFormCurvaturePotential g x (ψ x)
    let Q := fun p u x => η (p, x) • bundleGaussianPolynomial (Module.finrank ℝ E)
      (e p) (fun k => a k p) 6 u x
    let R := fun p t x => deriv (fun u => Q p u x) t - L (Q p t) x
    ∃ A ≥ 0, ∀ p ∈ C, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ q : M, ∀ j ≤ 2,
      let v := ((L^[j]) (R p t)) q
      (twoFormMetricData g q).inner v v ≤ A * t ^ (8 - 4 * j) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  dsimp only
  intro heik htrans
  let cov := (LeviCivita g).alternating 2
  let K := metricTwoFormCurvaturePotential g
  let L := fun ψ x => rawBundleConnLap g cov ψ x - K x (ψ x)
  let Q := fun p u => bundleGaussianPolynomial (Module.finrank ℝ E) (e p) (fun k => a k p) 6 u
  let Qη := fun p u x => η (p, x) • Q p u x
  let R := fun p t x => deriv (fun u => Qη p u x) t - L (Qη p t) x
  let Cn : Set (P × M) := (C ×ˢ univ) ∩ closure W
  let Cf : Set (P × M) := ((C ×ˢ univ) ∩ tsupport η) ∩ Wᶜ
  have hCn : IsCompact Cn := (hC.prod isCompact_univ).inter_right isClosed_closure
  have hCnV : Cn ⊆ V := fun _ hz => hWV hz.2
  have hCf : IsCompact Cf := ((hC.prod isCompact_univ).inter_right
    (isClosed_tsupport η)).inter_right hW.isClosed_compl
  have hCfU : Cf ⊆ U := fun _ hz => hηsupp hz.1.2
  have haη (k : ℕ) (hk : k ≤ 6) :
      ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
        (fun z => TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ)
          (E := fun x => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) z.2
          (η z • a k z.1 z.2)) U := hη.contMDiffOn.smul_totalSpace (ha k hk)
  obtain ⟨An, hAn, hnear⟩ :=
    exists_compact_time_bound_iterate_twoFormHeatOperator_residual_of_transport g hV
      (he.mono hVU) (a := a) 6 (fun k hk => (ha k hk).mono hVU) hCn hCnV 2 1
      (fun z hz => heik z (hVU hz)) htrans
  obtain ⟨Af, hAf, hfar⟩ :=
    exists_compact_time_bound_iterate_twoFormHeatOperator_residual_offDiagonal g hU he
      (a := fun k p x => η (p, x) • a k p x) 6 haη hCf hCfU
      (fun z hz => hpos z hz.1.1.1 hz.1.2 hz.2) 2 8 1 heik
  refine ⟨An + Af, add_nonneg hAn hAf, fun p hp t ht q j hj => ?_⟩
  change (twoFormMetricData g q).inner (((L^[j]) (R p t)) q) (((L^[j]) (R p t)) q) ≤ _
  by_cases hs : (p, q) ∈ tsupport η
  · by_cases hw : (p, q) ∈ W
    · have hz : (p, q) ∈ Cn := ⟨⟨hp, mem_univ _⟩, subset_closure hw⟩
      have hlocal := bundleGaussianResidual_iterate_cutoff_eq_of_eqOn_one g cov K K.contMDiff
        (Module.finrank ℝ E) hV (he.mono hVU) (τ := fun _ => t) contMDiffOn_const
        (fun _ _ => ht.1) hηone 6 (fun k hk => (ha k hk).mono hVU) j (hCnV hz)
      have hb := hnear (p, q) hz t ht j hj
      have hpow : 2 * ((6 : ℕ) : ℝ) - (Module.finrank ℝ E : ℝ) - 4 * j =
          ((8 - 4 * j : ℕ) : ℝ) := by
        rw [hdim, Nat.cast_sub (show 4 * j ≤ 8 by omega)]
        push_cast
        ring
      dsimp only at hb
      rw [hpow, Real.rpow_natCast] at hb
      have hexp : Real.exp (-e p q / t) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (hnonneg p hp q)) ht.1.le)
      rw [hlocal]
      exact (hb.trans (mul_le_of_le_one_right
        (mul_nonneg hAn (pow_nonneg ht.1.le _)) hexp)).trans
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hAf) (pow_nonneg ht.1.le _))
    · have hz : (p, q) ∈ Cf := ⟨⟨⟨hp, mem_univ _⟩, hs⟩, hw⟩
      have hb := hfar (p, q) hz t ht j hj
      have hQη : bundleGaussianPolynomial (Module.finrank ℝ E) (e p)
          (fun k x => η (p, x) • a k p x) 6 = Qη p := by
        funext u x
        exact bundleGaussianPolynomial_smul_coefficients _ _ _ _ _ _ _
      dsimp only at hb
      rw [hQη, Real.rpow_ofNat] at hb
      have hpw : t ^ 8 ≤ t ^ (8 - 4 * j) :=
        pow_le_pow_of_le_one ht.1.le ht.2 (Nat.sub_le _ _)
      exact hb.trans ((mul_le_mul_of_nonneg_left hpw hAf).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hAn) (pow_nonneg ht.1.le _)))
  · have hslice : q ∉ tsupport (fun x => η (p, x)) := by
      apply notMem_tsupport_iff_eventuallyEq.mpr
      exact (notMem_tsupport_iff_eventuallyEq.mp hs).comp_tendsto
        ((continuous_const.prodMk continuous_id).continuousAt (x := q))
    have hz := iterate_bundleHeatResidual_eq_zero_of_notMem_tsupport g cov K K.contMDiff
      (fun x => η (p, x)) (Q p) t j hslice
    change ((L^[j]) (R p t)) q = 0 at hz
    rw [hz]
    simp only [MetricFiberData.inner, map_zero]
    exact mul_nonneg (add_nonneg hAn hAf) (pow_nonneg ht.1.le _)

end IndexTheory
