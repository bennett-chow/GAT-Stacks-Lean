import IndexTheory.Geometry.CollarColumnAPSAdj

/-! # Smooth collar kernel and residual columns in the actual squared APS graph cores -/
noncomputable section
open Set Bundle Manifold DifferentialGeometry TopologicalSpace Filter
open scoped Manifold ContDiff Topology

namespace IndexTheory.Collar
open SpectralEta ModeSeries
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M]
  (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y)
  (WM : Whitney.Data (EuclideanSpace ℝ (Fin 4)) M) (K : Set M) [CompactSpace K]
  {h : SmoothRiemannianMetric (𝓡 3) Y} {oY : ManifoldOrientation (𝓡 3) Y 3}
  {g : SmoothRiemannianMetric (𝓡 4) M} {o : ManifoldOrientation (𝓡 4) M 4}
  {c : PartialDiffeomorph (ModelWithCorners.prod (𝓡 3) 𝓘(ℝ, ℝ)) (𝓡 4) (Y × ℝ) M ∞}
  {χ : C^∞⟮ModelWithCorners.prod (𝓡 3) 𝓘(ℝ, ℝ), Y × ℝ; 𝓘(ℝ), ℝ⟯}
  {hχ : tsupport χ ⊆ c.source} {V : Set (Y × ℝ)}
  (hc : IsometricNeckOn c h oY g o V) (hχV : tsupport χ ⊆ V)
  {U : Set (Y × ℝ)} (hU : IsOpen U) (hχU : ∀ p ∈ U, χ p = 1)
  {R ε : ℝ} (hR : 0 < R) (hAU : (univ : Set Y) ×ˢ Ioc (-R) 0 ⊆ U)
  (hwS : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ c.source)
  (hwV : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ V)
  {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ0 : ∀ u, R / 2 < u → ψ u = 0)
  (hψε : ∀ u, u < -ε → ψ u = 0) (hψ1 : ∀ᶠ u in 𝓝 (0 : ℝ), ψ u = 1)
  {t : ℝ} (ht : 0 < t)
  (u' : ℝ) (y' : Y) (e : Whitney.Data.EvenFibre WY.n) (e' : Whitney.Data.OddFibre WY.n)

include hc hχV hU hχU hR hAU hwS hwV hψ0 hψε hψ1

/-- The positive heat-kernel column belongs to the actual smooth squared APS graph. -/
theorem squaredSignatureGraph_cylColumn_mem_apsPlusCore :
    squaredSignatureGraph WM K g o (neckPushT c (modeSeriesPlus h oY (modeData_cylEven WY h oY hψ ht u' y' e) +
      modeSeriesPlus h oY (modeData_cylOdd WY h oY hψ ht u' y' e'))) ∈
      apsPlusCore WM K g o h oY c χ hχ := by
  let dE := modeData_cylEven WY h oY hψ ht u' y' e
  let dO := modeData_cylOdd WY h oY hψ ht u' y' e'
  have hWs := TupleNeckSupportedIn.add c
    (tupleNeckSupportedIn_modeSeriesPlus h oY c hwS hwV dE fun i s hs => by simp only [modeProfile_eq_zero_off hψ0 hψε _ u' t hs, mul_zero])
    (tupleNeckSupportedIn_modeSeriesPlus h oY c hwS hwV dO fun i s hs => by simp only [modeProfile_eq_zero_off hψ0 hψε _ u' t hs, mul_zero])
  have hp := neckPushT_mem_plus hc hWs
    (add_mem (modeSeriesPlus_mem_plus h oY dE) (modeSeriesPlus_mem_plus h oY dO))
  refine ⟨_, ⟨hp, ?_⟩, rfl⟩
  have hUS : U ⊆ c.source := by
    intro p hp
    apply hχ
    apply subset_tsupport χ
    change χ p ≠ 0
    rw [hχU p hp]
    exact one_ne_zero
  apply (mem_apsSquaredDomain h oY c χ hχ (Ici 0) _).mpr
  intro ξ lam hξ
  have ha := aps_cylColumn (hχ := hχ) WY hc hχV hU hUS hχU hR hAU hwS hwV
    hψ hψ0 hψε hψ1 ht u' y' e e' ξ lam hξ
  exact ⟨ha.1, fun hl => ha.2 (not_le.mp hl)⟩

/-- The positive cutoff commutator column belongs to the actual smooth squared APS graph. -/
theorem squaredSignatureGraph_cylCommutatorColumn_mem_apsPlusCore :
    squaredSignatureGraph WM K g o (neckPushT c (modeSeriesPlus h oY (modeData_commEven WY h oY hψ ht u' y' e) +
      modeSeriesPlus h oY (modeData_commOdd WY h oY hψ ht u' y' e'))) ∈
      apsPlusCore WM K g o h oY c χ hχ := by
  let dE := modeData_commEven WY h oY hψ ht u' y' e
  let dO := modeData_commOdd WY h oY hψ ht u' y' e'
  have hWs := TupleNeckSupportedIn.add c
    (tupleNeckSupportedIn_modeSeriesPlus h oY c hwS hwV dE fun i s hs => by simp only [modeCommutator_eq_zero_off hψ0 hψε _ u' t hs, mul_zero])
    (tupleNeckSupportedIn_modeSeriesPlus h oY c hwS hwV dO fun i s hs => by simp only [modeCommutator_eq_zero_off hψ0 hψε _ u' t hs, mul_zero])
  have hp := neckPushT_mem_plus hc hWs
    (add_mem (modeSeriesPlus_mem_plus h oY dE) (modeSeriesPlus_mem_plus h oY dO))
  refine ⟨_, ⟨hp, ?_⟩, rfl⟩
  have hUS : U ⊆ c.source := by
    intro p hp
    apply hχ
    apply subset_tsupport χ
    change χ p ≠ 0
    rw [hχU p hp]
    exact one_ne_zero
  apply (mem_apsSquaredDomain h oY c χ hχ (Ici 0) _).mpr
  intro ξ lam hξ
  have ha := aps_cylCommColumn (hχ := hχ) WY hc hχV hU hUS hχU hR hAU hwS hwV
    hψ hψ0 hψε hψ1 ht u' y' e e' ξ lam hξ
  exact ⟨ha.1, fun hl => ha.2 (not_le.mp hl)⟩

/-- The adjoint heat-kernel column belongs to the actual smooth squared APS graph. -/
theorem squaredSignatureGraph_cylAdjColumn_mem_apsMinusCore :
    squaredSignatureGraph WM K g o (neckPushT c (modeSeriesPlus h oY.opposite (modeData_cylEvenAdj WY h oY hψ ht u' y' e) +
      modeSeriesPlus h oY.opposite (modeData_cylOddAdj WY h oY hψ ht u' y' e'))) ∈
      apsMinusCore WM K g o h oY c χ hχ := by
  let dE := modeData_cylEvenAdj WY h oY hψ ht u' y' e
  let dO := modeData_cylOddAdj WY h oY hψ ht u' y' e'
  have hWs := TupleNeckSupportedIn.add c
    (tupleNeckSupportedIn_modeSeriesPlus h oY.opposite c hwS hwV dE fun i s hs => by simp only [adjProfile_eq_zero_off hψ0 hψε _ u' t hs, mul_zero])
    (tupleNeckSupportedIn_modeSeriesPlus h oY.opposite c hwS hwV dO fun i s hs => by simp only [adjProfile_eq_zero_off hψ0 hψε _ u' t hs, mul_zero])
  have hp := neckPushT_mem_plus hc.opposite hWs
    (add_mem (modeSeriesPlus_mem_plus h oY.opposite dE) (modeSeriesPlus_mem_plus h oY.opposite dO))
  rw [signatureComplex4_plus_opposite] at hp
  refine ⟨_, ⟨hp, ?_⟩, rfl⟩
  exact aps_neckPushT_adjColumn h oY hc hχV hU hχU hR hAU hwS hwV
    (adjProfile_aps hψ hψ1 ht u').1 (adjProfile_aps hψ hψ1 ht u').2
    (fun lam s hs => adjProfile_eq_zero_off hψ0 hψε lam u' t hs) dE dO

/-- The adjoint cutoff commutator column belongs to the actual smooth squared APS graph. -/
theorem squaredSignatureGraph_cylAdjCommutatorColumn_mem_apsMinusCore :
    squaredSignatureGraph WM K g o (neckPushT c (modeSeriesPlus h oY.opposite (modeData_commEvenAdj WY h oY hψ ht u' y' e) +
      modeSeriesPlus h oY.opposite (modeData_commOddAdj WY h oY hψ ht u' y' e'))) ∈
      apsMinusCore WM K g o h oY c χ hχ := by
  let dE := modeData_commEvenAdj WY h oY hψ ht u' y' e
  let dO := modeData_commOddAdj WY h oY hψ ht u' y' e'
  have hWs := TupleNeckSupportedIn.add c
    (tupleNeckSupportedIn_modeSeriesPlus h oY.opposite c hwS hwV dE fun i s hs => by simp only [adjCommutator_eq_zero_off hψ0 hψε _ u' t hs, mul_zero])
    (tupleNeckSupportedIn_modeSeriesPlus h oY.opposite c hwS hwV dO fun i s hs => by simp only [adjCommutator_eq_zero_off hψ0 hψε _ u' t hs, mul_zero])
  have hp := neckPushT_mem_plus hc.opposite hWs
    (add_mem (modeSeriesPlus_mem_plus h oY.opposite dE) (modeSeriesPlus_mem_plus h oY.opposite dO))
  rw [signatureComplex4_plus_opposite] at hp
  refine ⟨_, ⟨hp, ?_⟩, rfl⟩
  exact aps_neckPushT_adjColumn h oY hc hχV hU hχU hR hAU hwS hwV
    (adjCommutator_aps hψ1 t u').1 (adjCommutator_aps hψ1 t u').2
    (fun lam s hs => adjCommutator_eq_zero_off hψ0 hψε lam u' t hs) dE dO

end IndexTheory.Collar
