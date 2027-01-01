import IndexTheory.Geometry.CollarNeckPushDirac
import IndexTheory.Geometry.CollarModeForm
import IndexTheory.Geometry.CollarCylinderKernel4

/-!
# Collar mode forms in Whitney coordinates

The Whitney value of a pushed-forward collar mode form at a neck point is `f(t)` times the
collar embedding of the eigenform's Whitney vectors, so each term of the carried-over cylinder
kernel is the value of an actual smooth form on the manifold.
-/
noncomputable section
open Set Bundle Manifold DifferentialGeometry TopologicalSpace
open scoped Manifold ContDiff Topology

namespace IndexTheory

/-! ### Whitney values of pushed-forward collar forms (APS step A2.4, H2) -/

namespace Collar

section WhitneyPush

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {M : Type*} [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M] [T2Space M]
  (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y) (WM : Whitney.Data EM M)
  (c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) (Y × ℝ) M ∞)

omit [T2Space Y] [FiniteDimensional ℝ EM] in
/-- **Reading slices of a pushed-forward form in Whitney coordinates**: along the neck, the
tangential part of `ι^M (push w)(c p)` is `ι^Y` of the slice of `w`. -/
theorem neckSpace_formVec_neckPush {k : ℕ} {w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k}
    (hw : NeckSupported c w) {y : Y} {t : ℝ} (hp : ((y, t) : Y × ℝ) ∈ c.source) :
    (WM.ι k (c (y, t)) (neckPush c w (c (y, t)))).compContinuousLinearMap
        (Whitney.neckSpace WY WM c (y, t)) =
      WY.formVec k (slice t w) y := by
  set L := (c.isLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) ∞ hp).mfderivToContinuousLinearEquiv
    (by simp)
  refine (neck_slice_eq WY WM c c.open_source c.contMDiffOn hp rfl L (fun v => rfl)
    (neckPush c w (c (y, t)))).trans ?_
  unfold Whitney.Data.formVec
  congr 1
  have hx : c (y, t) ∈ c.target := c.toPartialEquiv.map_source hp
  have hσ : c.symm (c (y, t)) = (y, t) := c.toPartialEquiv.left_inv hp
  rw [neckPush_apply_of_mem c hw ⟨c (y, t), hx⟩, neckPull_apply, slice_apply_eq_comp]
  unfold tanPart pullCov
  ext v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  change (w (c.symm (c (y, t)))) (fun i => mfderiv 𝓘(ℝ, EM) ((𝓡 3).prod 𝓘(ℝ, ℝ)) c.symm (c (y, t))
    (L (ContinuousLinearMap.inl ℝ _ ℝ (v i)))) = (w (y, t)) (fun i => ContinuousLinearMap.inl ℝ _ ℝ (v i))
  rw [hσ]
  congr 1
  funext i
  have := neck_mfderiv_symm_comp c hp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 3)) ℝ (v i))
  rw [hσ] at this
  exact this

omit [T2Space Y] in
theorem formVec_smul {k : ℕ} (r : ℝ) (w : DifferentialForm (𝓡 3) Y k) (y : Y) :
    WY.formVec k (r • w) y = r • WY.formVec k w y := by
  unfold Whitney.Data.formVec
  rw [DifferentialForm.smul_apply]
  exact (WY.ι k y).map_smul r (w y)

omit [T2Space Y] in
theorem formVec_neg {k : ℕ} (w : DifferentialForm (𝓡 3) Y k) (y : Y) :
    WY.formVec k (-w) y = -WY.formVec k w y := by
  rw [← neg_one_smul ℝ w, formVec_smul]
  exact neg_one_smul ℝ (WY.formVec k w y)

variable (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)
  (g : SmoothRiemannianMetric 𝓘(ℝ, EM) M) (o : ManifoldOrientation 𝓘(ℝ, EM) M 4)

/-- **Whitney value of a pushed-forward collar mode form**: at a neck point `c (y, t)`,
`ι^M (push (modeForm f ξ)) = f(t) · Emb⁺ (V_{ξ_ev}(y), V_{ξ_odd}(y))`. -/
theorem formVec4_neckPushT_modeForm {V : Set (Y × ℝ)} (hc : IsometricNeckOn c h oY g o V)
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (ξ : DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 1 × DifferentialForm (𝓡 3) Y 2 ×
      DifferentialForm (𝓡 3) Y 3)
    (hsupp : TupleNeckSupportedIn c V (modeForm h oY f hf ξ)) {y : Y} {t : ℝ}
    (hp : ((y, t) : Y × ℝ) ∈ c.source) (hpV : ((y, t) : Y × ℝ) ∈ V) :
    formVec4 WM (neckPushT c (modeForm h oY f hf ξ)) (c (y, t)) =
      f t • embPlus WY WM h oY c.symm (c (y, t))
        (WY.pairVec (ξ.1, ξ.2.2.1) y, WY.oddPairVec (ξ.2.1, ξ.2.2.2) y) := by
  set Φ := modeForm h oY f hf ξ with hΦ
  have hplus := neckPushT_mem_plus hc hsupp (modeForm_mem_plus h oY f hf ξ)
  have hx : c (y, t) ∈ c.target := c.toPartialEquiv.map_source hp
  have hσ : c.symm (c (y, t)) = (y, t) := c.toPartialEquiv.left_inv hp
  set L := (c.isLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) ∞ hp).mfderivToContinuousLinearEquiv
    (by simp)
  have key := embPlus_extr_formVec4 WY WM h oY g o c c.open_source c.contMDiffOn hp rfl L
    (fun v => rfl) c.symm c.open_target c.symm.contMDiffOn
    (fun z hz => c.toPartialEquiv.map_target hz) (fun z hz => c.toPartialEquiv.right_inv hz) hx hσ
    (hc.iso _ hpV) (hc.orient _ hp hpV) hplus
  rw [← key]
  obtain ⟨h0, h1, h2, h3, -⟩ := hsupp
  obtain ⟨s0, s1, s2, s3⟩ := slicesMode_modeForm h oY f hf ξ t
  have e0 := neckSpace_formVec_neckPush WY WM c h0.neckSupported hp
  have e1 := neckSpace_formVec_neckPush WY WM c h1.neckSupported hp
  have e2 := neckSpace_formVec_neckPush WY WM c h2.neckSupported hp
  have e3 := neckSpace_formVec_neckPush WY WM c h3.neckSupported hp
  rw [hσ, extrEven_apply, extrOdd_apply]
  unfold formVec4
  simp only [Whitney.FormFibre4.pr₀_mk, Whitney.FormFibre4.pr₁_mk, Whitney.FormFibre4.pr₂_mk,
    Whitney.FormFibre4.pr₃_mk]
  change embPlus WY WM h oY c.symm (c (y, t))
      (Whitney.Data.EvenFibre.mk
        ((WM.ι 0 (c (y, t)) (neckPush c Φ.1 (c (y, t)))).compContinuousLinearMap
          (Whitney.neckSpace WY WM c (y, t)))
        ((WM.ι 2 (c (y, t)) (neckPush c Φ.2.2.1 (c (y, t)))).compContinuousLinearMap
          (Whitney.neckSpace WY WM c (y, t))),
      Whitney.Data.OddFibre.mk
        ((WM.ι 1 (c (y, t)) (neckPush c Φ.2.1 (c (y, t)))).compContinuousLinearMap
          (Whitney.neckSpace WY WM c (y, t)))
        (-(WM.ι 3 (c (y, t)) (neckPush c Φ.2.2.2.1 (c (y, t)))).compContinuousLinearMap
          (Whitney.neckSpace WY WM c (y, t)))) = _
  rw [e0, e1, e2, e3, s0, s1, s2, ← formVec_neg, s3, formVec_smul, formVec_smul, formVec_smul,
    formVec_smul, ← map_smul]
  rfl

end WhitneyPush

end Collar

end IndexTheory
