import IndexTheory.Geometry.CollarAdjCommutatorD2Value
import IndexTheory.Geometry.CollarColumnD2Minus

/-!
# The squared signature operator on the actual collar commutator

The transported residual kernel is the Whitney value of the squared signature
operator on its smooth collar column, rather than merely a formal profile.
-/
noncomputable section
open Set Filter Topology Bundle Manifold DifferentialGeometry TopologicalSpace
open scoped Manifold ContDiff BigOperators
namespace IndexTheory.Collar
open SpectralEta

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {M : Type*} [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M] [T2Space M]
  [SigmaCompactSpace M]
  (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y) (WM : Whitney.Data EM M)
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)
  (g : SmoothRiemannianMetric 𝓘(ℝ, EM) M) (o : ManifoldOrientation 𝓘(ℝ, EM) M 4)
  (c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) (Y × ℝ) M ∞)
  {χ : C^∞⟮(𝓡 3).prod 𝓘(ℝ, ℝ), Y × ℝ; 𝓘(ℝ), ℝ⟯} {hχ : tsupport χ ⊆ c.source}

include hχ in
/-- The Whitney value of `D²` on the actual cutoff-commutator column is its transported
`D²`-profile kernel. All collar supports and the isometric neck are the same ones. -/
theorem formVec4_dirac_dirac_cylAdjCommutatorColumn {V : Set (Y × ℝ)}
    (hc : IsometricNeckOn c h oY g o V) (hχV : tsupport χ ⊆ V)
    (W : Opens (Y × ℝ)) (hWV : (W : Set (Y × ℝ)) ⊆ V)
    (hWs : (W : Set (Y × ℝ)) ⊆ c.source) {U : Set (Y × ℝ)} (hU : IsOpen U)
    (hUS : U ⊆ c.source) (hχU : ∀ p ∈ U, χ p = 1) {R ε : ℝ} (hR : 0 < R)
    (hAU : (univ : Set Y) ×ˢ Ioc (-R) 0 ⊆ U) (hAW : (univ : Set Y) ×ˢ Ioc (-R) 0 ⊆ W)
    (hwS : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ c.source)
    (hwV : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ V)
    {K : Set M} (hK : IsCompact K) (hAK : c '' ((univ : Set Y) ×ˢ Ioc (-R) 0) ⊆ K)
    (hKs : ∀ p ∈ c.source, c p ∈ K → -R / 2 ≤ p.2 → p.2 ≤ ε → p.2 ≤ 0)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ0 : ∀ u, R / 2 < u → ψ u = 0)
    (hψε : ∀ u, u < -ε → ψ u = 0) {B : ℝ}
    (hB : ∀ j ∈ Finset.Icc 1 4, ∀ x, |deriv^[j] ψ x| ≤ B)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) {y' : Y} {u' : ℝ}
    (hu' : 0 ≤ u') {x' : M} (hx' : c.symm x' = (y', -u')) (b : Whitney.FormFibre4 WM.n)
    {x : M} (hxK : x ∈ K) :
    formVec4 WM ((signatureComplex4 g o).dirac ((signatureComplex4 g o).dirac (neckPushT c
        (modeSeriesPlus h oY.opposite (modeData_commEvenAdj WY h oY hψ ht u' y'
            (extrEven WY WM c (y', -u') b)) +
          modeSeriesPlus h oY.opposite (modeData_commOddAdj WY h oY hψ ht u' y'
            (extrOdd WY WM c (y', -u') b)))))) x =
      neckWeight c (fun _ => 1) x • cylAdjCommutatorD2Kernel4 WY WM h oY c c.symm ψ t x x' b := by
  obtain ⟨m, hm, hm0, hdom⟩ := exists_apsMode_uniform_le h oY ht ht1
  obtain ⟨K₁, N, _, hUbound⟩ := exists_adjCommutatorD2_uniform_bound h oY hψ hB
  obtain ⟨mD, hmD, _, hmD0, hdomD⟩ := hUbound t ht ht1
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 1 (by simp) 0)
  have hb1 (s : ℝ) : |deriv ψ (-s)| ≤ B := hB 1 (by simp) (-s)
  have hb2 (s : ℝ) : |deriv (deriv ψ) (-s)| ≤ B := hB 2 (by simp) (-s)
  have hdomf : ∀ i s y, s ≤ 0 → |adjCommutator ψ (evenSigEigenvalue h oY i) u' t s| *
      Real.sqrt (evenModeDensity h oY i y * evenModeDensity h oY i y') ≤ (3 * B) * m i := by
    intro i s y hs
    have hk := hdom i t le_rfl ht1 (-s) u' y y' (by linarith) hu'
    have hρ := Real.sqrt_nonneg (evenModeDensity h oY i y * evenModeDensity h oY i y')
    unfold adjCommutator
    rw [(hasDerivAt_apsHeatKernelAdj (evenSigEigenvalue h oY i) ht (-s) u').deriv]
    calc _ ≤ (|deriv (deriv ψ) (-s)| * |apsHeatKernelAdj (evenSigEigenvalue h oY i) t (-s) u'| +
          2 * |deriv ψ (-s)| * |apsHeatKernelAdjDu (evenSigEigenvalue h oY i) t (-s) u'|) *
          Real.sqrt (evenModeDensity h oY i y * evenModeDensity h oY i y') := by
            gcongr
            simpa only [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)] using abs_add_le
              (deriv (deriv ψ) (-s) * apsHeatKernelAdj (evenSigEigenvalue h oY i) t (-s) u')
              (2 * deriv ψ (-s) * apsHeatKernelAdjDu (evenSigEigenvalue h oY i) t (-s) u')
      _ ≤ B * m i + 2 * B * m i := by
        rw [add_mul, mul_assoc, mul_assoc]
        exact add_le_add (mul_le_mul (hb2 s) hk.2.1 (by positivity) (by positivity))
          (mul_le_mul (mul_le_mul_of_nonneg_left (hb1 s) (by norm_num)) hk.2.2.2 (by positivity)
            (by positivity))
      _ = _ := by ring
  have hdomD' : ∀ i s y, s ≤ 0 →
      |-deriv (deriv (adjCommutator ψ (evenSigEigenvalue h oY i) u' t)) s +
          evenSigEigenvalue h oY i ^ 2 * adjCommutator ψ (evenSigEigenvalue h oY i) u' t s| *
          Real.sqrt (evenModeDensity h oY i y * evenModeDensity h oY i y') ≤ mD i := by
    intro i s y hs
    refine (hdomD i u' s y y' (by linarith) hu').trans ?_
    apply mul_le_of_le_one_right (hmD0 i)
    apply Real.exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  have hD := formVec4_dirac_dirac_modeColumnMinus (hχ := hχ) WY WM h oY g o.opposite c hc.opposite hχV W hWV hWs hU hUS hχU hR hAU hAW
    hwS hwV hK hAK hKs (fun i => contDiff_adjCommutator hψ (evenSigEigenvalue h oY i) u' t)
    (fun i s hs => adjCommutator_eq_zero_off hψ0 hψε _ u' t hs) (hm.mul_left _) hmD hdomf hdomD'
    (extrEven WY WM c (y', -u') b) (extrOdd WY WM c (y', -u') b)
    (modeData_commEvenAdj WY h oY hψ ht u' y' _) (modeData_commOddAdj WY h oY hψ ht u' y' _)
    (modeData_commD2EvenAdj WY h oY hψ ht u' y' _) (modeData_commD2OddAdj WY h oY hψ ht u' y' _) hxK
  simp only [signatureComplex4_dirac_opposite] at hD
  rw [hD]
  exact formVec4_cylAdjCommutatorD2Column WY WM h oY g o c hc hwS hwV hKs hψ hψ0 hψε hB ht ht1
    hu' hx' b hxK

end IndexTheory.Collar
