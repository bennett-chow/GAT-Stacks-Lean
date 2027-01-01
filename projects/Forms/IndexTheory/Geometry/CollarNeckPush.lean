import IndexTheory.DeRham.DeRhamMayerVietoris
import IndexTheory.Geometry.CollarOmegaPlus

/-!
# Pushing collar forms to the manifold

A form on `Y × ℝ` supported in a compact subset of the neck domain is pushed forward to the
manifold by the inverse neck map and extended by zero. Pushforward commutes with the exterior
derivative and, where the neck is isometric and orientation-preserving, with every operator that
is natural under such isometries, in particular the Hodge stars.
-/
noncomputable section
open Set Bundle Manifold DifferentialGeometry TopologicalSpace
open scoped Manifold ContDiff Topology

namespace IndexTheory

/-! ### Pushing collar forms forward along the neck (APS step A2.4, H5)

For a partial diffeomorphism `c : Y × ℝ ⇢ M` (the neck) and a form `w` on `Y × ℝ` vanishing off a
compact subset of `c.source`, `neckPush c w` is the form on `M` equal to `(c⁻¹)^* w` on `c.target`
and to `0` elsewhere. It commutes with `d`. -/

section FormLocality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]

/-- **Locality of `d`**: a form vanishing on an open set has exterior derivative vanishing there. -/
theorem exteriorDerivative_apply_eq_zero_of_isOpen {k : ℕ} {α : DifferentialForm I M k}
    {O : Set M} (hO : IsOpen O) (hα : ∀ z ∈ O, α z = 0) {z : M} (hz : z ∈ O) :
    DifferentialForm.exteriorDerivative α z = 0 := by
  let W : Opens M := ⟨O, hO⟩
  have h0 : DeRham.restrictOpens I W k α = 0 := by
    apply ContMDiffSection.ext
    intro p
    rw [DeRham.restrictOpens_apply]
    exact hα p p.2
  have h1 := DeRham.exteriorDerivative_restrictOpens I W α
  have hz0 : DifferentialForm.exteriorDerivative (0 : DifferentialForm I W k) = 0 :=
    (DifferentialForm.exteriorDerivativeLinearMap (IM := I) (M := W) k).map_zero
  rw [h0, hz0] at h1
  have h2 := congrArg (fun β : DifferentialForm I W (k + 1) => β ⟨z, hz⟩) h1
  simp only [DeRham.restrictOpens_apply] at h2
  exact h2.symm

end FormLocality

namespace Collar

section NeckPush

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {M : Type*} [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M]
  (c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) (Y × ℝ) M ∞)

/-- The target of the neck as an open subset of `M`. -/
def neckTarget : Opens M := ⟨c.target, c.open_target⟩

omit [IsManifold (𝓡 3) ∞ Y] [IsManifold 𝓘(ℝ, EM) ∞ M] in
theorem contMDiff_neckInv :
    ContMDiff 𝓘(ℝ, EM) ((𝓡 3).prod 𝓘(ℝ, ℝ)) ∞ (fun z : neckTarget c => c.symm z) :=
  c.symm.contMDiffOn.comp_contMDiff contMDiff_subtype_val fun z => z.2

/-- Pullback of a collar form to the neck target along `c⁻¹`. -/
def neckPull {k : ℕ} (w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k) :
    DifferentialForm 𝓘(ℝ, EM) (neckTarget c) k :=
  DifferentialForm.pullback _ (contMDiff_neckInv c) w

/-- `w` vanishes off a compact subset of the neck source. -/
def NeckSupported {k : ℕ} (w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k) : Prop :=
  ∃ K : Set (Y × ℝ), IsCompact K ∧ K ⊆ c.source ∧ ∀ p ∉ K, w p = 0

omit [IsManifold (𝓡 3) ∞ Y] [IsManifold 𝓘(ℝ, EM) ∞ M] in
private theorem np_isClosed_image [T2Space M] {K : Set (Y × ℝ)} (hK : IsCompact K)
    (hKs : K ⊆ c.source) : IsClosed (c '' K) :=
  (hK.image_of_continuousOn (c.toOpenPartialHomeomorph.continuousOn.mono hKs)).isClosed

private theorem np_extend_eq_zero {k : ℕ} {w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k}
    {K : Set (Y × ℝ)} (hw : ∀ p ∉ K, w p = 0) {z : M} (hz : z ∉ c '' K) :
    DeRham.extendByZero 𝓘(ℝ, EM) (neckPull c w) z = 0 := by
  by_cases hzA : z ∈ neckTarget c
  · rw [DeRham.extendByZero_of_mem _ _ hzA]
    have hp : c.symm z ∉ K := fun hp => hz ⟨c.symm z, hp, c.toPartialEquiv.right_inv hzA⟩
    change (w (c.symm z)).compContinuousLinearMap _ = 0
    rw [hw _ hp]
    rfl
  · unfold DeRham.extendByZero
    exact dite_eq_right hzA

theorem contMDiffAt_formCoord_neckPull [T2Space M] {k : ℕ}
    {w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k} (hw : NeckSupported c w) (x : M) :
    ContMDiffAt 𝓘(ℝ, EM) 𝓘(ℝ, EM [⋀^Fin k]→L[ℝ] ℝ) ∞
      (DeRham.formCoord 𝓘(ℝ, EM) x (DeRham.extendByZero 𝓘(ℝ, EM) (neckPull c w))) x := by
  obtain ⟨K, hK, hKs, hwK⟩ := hw
  by_cases hx : x ∈ neckTarget c
  · exact DeRham.contMDiffAt_formCoord_extendByZero _ _ hx
  · have hxK : x ∉ c '' K := fun ⟨p, hp, hpx⟩ => hx (hpx ▸ c.toPartialEquiv.map_source (hKs hp))
    refine (contMDiffAt_const (c := (0 : EM [⋀^Fin k]→L[ℝ] ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(np_isClosed_image c hK hKs).isOpen_compl.mem_nhds hxK] with z hz
    unfold DeRham.formCoord
    rw [np_extend_eq_zero c hwK hz]
    rfl

open Classical in
/-- **Pushforward of a collar form along the neck**, extended by zero. It is `0` unless `w`
vanishes off a compact subset of the neck source. -/
def neckPush [T2Space M] {k : ℕ} (w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k) :
    DifferentialForm 𝓘(ℝ, EM) M k :=
  if hw : NeckSupported c w then
    DeRham.formOfCoord _ (DeRham.extendByZero _ (neckPull c w)) (contMDiffAt_formCoord_neckPull c hw)
  else 0

theorem neckPush_apply [T2Space M] {k : ℕ} {w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k}
    (hw : NeckSupported c w) (x : M) :
    neckPush c w x = DeRham.extendByZero 𝓘(ℝ, EM) (neckPull c w) x := by
  unfold neckPush
  split_ifs
  rfl

/-- On the neck target, the pushforward is the pullback along `c⁻¹`. -/
theorem neckPush_apply_of_mem [T2Space M] {k : ℕ}
    {w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k} (hw : NeckSupported c w) (z : neckTarget c) :
    neckPush c w z = neckPull c w z := by
  rw [neckPush_apply c hw, DeRham.extendByZero_val]

theorem neckPush_apply_of_not_mem [T2Space M] {k : ℕ}
    {w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k} {x : M} (hx : x ∉ c.target) :
    neckPush c w x = 0 := by
  unfold neckPush
  split_ifs with hw
  · show DeRham.extendByZero _ _ x = 0
    unfold DeRham.extendByZero
    exact dite_eq_right hx
  · rfl

theorem neckPush_restrict [T2Space M] {k : ℕ}
    {w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k} (hw : NeckSupported c w) :
    DeRham.restrictOpens 𝓘(ℝ, EM) (neckTarget c) k (neckPush c w) = neckPull c w := by
  apply ContMDiffSection.ext
  intro z
  rw [DeRham.restrictOpens_apply, neckPush_apply_of_mem c hw]

omit [IsManifold 𝓘(ℝ, EM) ∞ M] in
/-- The exterior derivative of a neck-supported form is neck-supported. -/
theorem neckSupported_exteriorDerivative [T2Space Y] {k : ℕ}
    {w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k} (hw : NeckSupported c w) :
    NeckSupported c (DifferentialForm.exteriorDerivative w) := by
  obtain ⟨K, hK, hKs, hwK⟩ := hw
  refine ⟨K, hK, hKs, fun p hp => ?_⟩
  exact exteriorDerivative_apply_eq_zero_of_isOpen hK.isClosed.isOpen_compl
    (fun z hz => hwK z hz) hp

/-- **The pushforward commutes with `d`.** -/
theorem neckPush_exteriorDerivative [T2Space Y] [T2Space M] {k : ℕ}
    {w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k} (hw : NeckSupported c w) :
    neckPush c (DifferentialForm.exteriorDerivative w) =
      DifferentialForm.exteriorDerivative (neckPush c w) := by
  have hdw := neckSupported_exteriorDerivative c hw
  apply ContMDiffSection.ext
  intro x
  by_cases hx : x ∈ c.target
  · have h1 := DeRham.exteriorDerivative_restrictOpens 𝓘(ℝ, EM) (neckTarget c) (neckPush c w)
    rw [neckPush_restrict c hw] at h1
    have h2 := congrArg (fun β : DifferentialForm 𝓘(ℝ, EM) (neckTarget c) (k + 1) => β ⟨x, hx⟩) h1
    simp only [DeRham.restrictOpens_apply] at h2
    rw [← h2, neckPush_apply_of_mem c hdw ⟨x, hx⟩]
    unfold neckPull
    rw [DifferentialForm.exteriorDerivative_pullback]
  · rw [neckPush_apply_of_not_mem c hx]
    obtain ⟨K, hK, hKs, hwK⟩ := hw
    have hxK : x ∉ c '' K := fun ⟨p, hp, hpx⟩ => hx (hpx ▸ c.toPartialEquiv.map_source (hKs hp))
    refine (exteriorDerivative_apply_eq_zero_of_isOpen (np_isClosed_image c hK hKs).isOpen_compl
      (fun z hz => ?_) hxK).symm
    rw [neckPush_apply c ⟨K, hK, hKs, hwK⟩]
    exact np_extend_eq_zero c hwK hz

end NeckPush

end Collar

namespace Collar

section NeckPushStar

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {M : Type*} [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M]
  (c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) (Y × ℝ) M ∞)

omit [IsManifold (𝓡 3) ∞ Y] [IsManifold 𝓘(ℝ, EM) ∞ M] in
/-- `d(c⁻¹)_{c p} ∘ dc_p = id`. -/
theorem neck_mfderiv_symm_comp {p : Y × ℝ} (hp : p ∈ c.source)
    (v : TangentSpace ((𝓡 3).prod 𝓘(ℝ, ℝ)) p) :
    mfderiv 𝓘(ℝ, EM) ((𝓡 3).prod 𝓘(ℝ, ℝ)) c.symm (c p)
      (mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) c p v) = v := by
  have h1 : MDifferentiableAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) c p :=
    (c.contMDiffOn.contMDiffAt (c.open_source.mem_nhds hp)).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, EM) ((𝓡 3).prod 𝓘(ℝ, ℝ)) c.symm (c p) :=
    (c.symm.contMDiffOn.contMDiffAt (c.open_target.mem_nhds
      (c.toPartialEquiv.map_source hp))).mdifferentiableAt (by simp)
  have h3 : mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) ((𝓡 3).prod 𝓘(ℝ, ℝ)) (c.symm ∘ c) p =
      mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) ((𝓡 3).prod 𝓘(ℝ, ℝ)) id p := by
    refine Filter.EventuallyEq.mfderiv_eq ?_
    filter_upwards [c.open_source.mem_nhds hp] with q hq
    exact c.toPartialEquiv.left_inv hq
  rw [mfderiv_comp p h2 h1, mfderiv_id] at h3
  exact congrArg (fun T => T v) h3

omit [IsManifold (𝓡 3) ∞ Y] [IsManifold 𝓘(ℝ, EM) ∞ M] in
/-- `dc_{c⁻¹ x} ∘ d(c⁻¹)_x = id`. -/
theorem neck_mfderiv_comp_symm {x : M} (hx : x ∈ c.target) (u : TangentSpace 𝓘(ℝ, EM) x) :
    mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) c (c.symm x)
      (mfderiv 𝓘(ℝ, EM) ((𝓡 3).prod 𝓘(ℝ, ℝ)) c.symm x u) = u := by
  have h1 : MDifferentiableAt 𝓘(ℝ, EM) ((𝓡 3).prod 𝓘(ℝ, ℝ)) c.symm x :=
    (c.symm.contMDiffOn.contMDiffAt (c.open_target.mem_nhds hx)).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) c (c.symm x) :=
    (c.contMDiffOn.contMDiffAt (c.open_source.mem_nhds
      (c.toPartialEquiv.map_target hx))).mdifferentiableAt (by simp)
  have h3 : mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EM) (c ∘ c.symm) x = mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EM) id x := by
    refine Filter.EventuallyEq.mfderiv_eq ?_
    filter_upwards [c.open_target.mem_nhds hx] with q hq
    exact c.toPartialEquiv.right_inv hq
  rw [mfderiv_comp x h2 h1, mfderiv_id] at h3
  exact congrArg (fun T => T u) h3

omit [IsManifold (𝓡 3) ∞ Y] [IsManifold 𝓘(ℝ, EM) ∞ M] in
theorem mfderiv_neckInv (z : neckTarget c) :
    mfderiv 𝓘(ℝ, EM) ((𝓡 3).prod 𝓘(ℝ, ℝ)) (fun z : neckTarget c => c.symm z) z =
      mfderiv 𝓘(ℝ, EM) ((𝓡 3).prod 𝓘(ℝ, ℝ)) c.symm (z : M) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, EM) ((𝓡 3).prod 𝓘(ℝ, ℝ)) c.symm (z : M) :=
    (c.symm.contMDiffOn.contMDiffAt (c.open_target.mem_nhds z.2)).mdifferentiableAt (by simp)
  have := h1.hasMFDerivAt.comp z (hasMFDerivAt_subtype_val (I := 𝓘(ℝ, EM)) (neckTarget c) z)
  refine this.mfderiv.trans ?_
  ext v
  rfl

theorem neckPull_apply {k : ℕ} (w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k)
    (z : neckTarget c) :
    neckPull c w z = (w (c.symm z)).compContinuousLinearMap
      (mfderiv 𝓘(ℝ, EM) ((𝓡 3).prod 𝓘(ℝ, ℝ)) c.symm (z : M)) := by
  unfold neckPull
  rw [DifferentialForm.pullback_apply]
  congr 1
  exact mfderiv_neckInv c z

variable [FiniteDimensional ℝ EM] [T2Space M] [T2Space Y]
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)
  (g : SmoothRiemannianMetric 𝓘(ℝ, EM) M) (o : ManifoldOrientation 𝓘(ℝ, EM) M 4)

/-- **Pointwise natural operators commute with the neck pushforward.** If `S_N`, `S_M` are
operators on forms that are natural under orientation-preserving isometries of tangent spaces
(as the Hodge stars are) and the neck is an orientation-preserving isometry from `h + dt²` on a
set `V` off which `w` vanishes, then `push (S_N w) = S_M (push w)`. -/
theorem neckPush_natural {k l : ℕ}
    (SN : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k →
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) l)
    (SM : DifferentialForm 𝓘(ℝ, EM) M k → DifferentialForm 𝓘(ℝ, EM) M l)
    (hnat : ∀ (p : Y × ℝ) (x : M)
      (L : TangentSpace ((𝓡 3).prod 𝓘(ℝ, ℝ)) p ≃L[ℝ] TangentSpace 𝓘(ℝ, EM) x),
      (∀ v w, g.inner x (L v) (L w) = (productMetric h).inner p v w) →
      Orientation.map (Fin 4) L.toLinearEquiv ((timeFirstOrientation h oY).orientation p) =
        o.orientation x →
      ∀ α w, w p = (α x).compContinuousLinearMap L.toContinuousLinearMap →
        SN w p = (SM α x).compContinuousLinearMap L.toContinuousLinearMap)
    (hzM : ∀ α x, α x = 0 → SM α x = 0) (hzN : ∀ w p, w p = 0 → SN w p = 0)
    {V : Set (Y × ℝ)}
    (hiso : ∀ p ∈ V, ∀ v w : TangentSpace ((𝓡 3).prod 𝓘(ℝ, ℝ)) p,
      g.inner (c p) (mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) c p v)
        (mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) c p w) = (productMetric h).inner p v w)
    (hor : ∀ p (hp : p ∈ c.source), p ∈ V →
      Orientation.map (Fin 4) ((c.isLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) ∞
        hp).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
        ((timeFirstOrientation h oY).orientation p) = o.orientation (c p))
    {w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k} (hw : NeckSupported c w)
    (hV : ∀ p, w p ≠ 0 → p ∈ V) :
    neckPush c (SN w) = SM (neckPush c w) := by
  have hSw : NeckSupported c (SN w) := by
    obtain ⟨K, hK, hKs, hwK⟩ := hw
    exact ⟨K, hK, hKs, fun p hp => hzN w p (hwK p hp)⟩
  apply ContMDiffSection.ext
  intro x
  by_cases hx : x ∈ c.target
  · rw [neckPush_apply_of_mem c hSw ⟨x, hx⟩]
    obtain ⟨p, hp, rfl⟩ : ∃ p ∈ c.source, c p = x :=
      ⟨c.symm x, c.toPartialEquiv.map_target hx, c.toPartialEquiv.right_inv hx⟩
    have hpp : c.symm (c p) = p := c.toPartialEquiv.left_inv hp
    rw [neckPull_apply]
    change (SN w (c.symm (c p))).compContinuousLinearMap _ = _
    rw [hpp]
    by_cases hpV : p ∈ V
    · let L := (c.isLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) ∞
        hp).mfderivToContinuousLinearEquiv (by simp)
      have hLv : ∀ v, L v = mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) c p v := fun v => rfl
      have hpush : neckPush c w (c p) = (w p).compContinuousLinearMap
          (mfderiv 𝓘(ℝ, EM) ((𝓡 3).prod 𝓘(ℝ, ℝ)) c.symm (c p)) := by
        rw [neckPush_apply_of_mem c hw ⟨c p, hx⟩, neckPull_apply]
        change (w (c.symm (c p))).compContinuousLinearMap _ = _
        rw [hpp]
      have hwp : w p = (neckPush c w (c p)).compContinuousLinearMap L.toContinuousLinearMap := by
        rw [hpush]
        ext v
        show (w p) v = (w p) (fun i => mfderiv 𝓘(ℝ, EM) ((𝓡 3).prod 𝓘(ℝ, ℝ)) c.symm (c p) (L (v i)))
        congr 1
        funext i
        exact (neck_mfderiv_symm_comp c hp (v i)).symm
      have key := hnat p (c p) L (fun v w => hiso p hpV v w) (hor p hp hpV) (neckPush c w) w hwp
      rw [key]
      ext u
      show (SM (neckPush c w) (c p)) (fun i => L (mfderiv 𝓘(ℝ, EM) ((𝓡 3).prod 𝓘(ℝ, ℝ)) c.symm
        (c p) (u i))) = (SM (neckPush c w) (c p)) u
      congr 1
      funext i
      have := neck_mfderiv_comp_symm c hx (u i)
      rw [hpp] at this
      exact this
    · have hw0 : w p = 0 := by
        by_contra hne
        exact hpV (hV p hne)
      rw [hzN w p hw0, hzM _ _ ?_]
      · rfl
      · rw [neckPush_apply_of_mem c hw ⟨c p, hx⟩, neckPull_apply]
        change (w (c.symm (c p))).compContinuousLinearMap _ = 0
        rw [hpp, hw0]
        rfl
  · rw [neckPush_apply_of_not_mem c hx, hzM _ _ (neckPush_apply_of_not_mem c hx)]

end NeckPushStar

end Collar

/-! #### Stars vanish where their argument does -/

section StarZero

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)

private theorem np_refl_or (x : M) :
    Orientation.map (Fin 4) (ContinuousLinearEquiv.refl ℝ (TangentSpace I x)).toLinearEquiv
      (o.orientation x) = o.orientation x := by
  rw [show (ContinuousLinearEquiv.refl ℝ (TangentSpace I x)).toLinearEquiv =
    LinearEquiv.refl ℝ (TangentSpace I x) from rfl, Orientation.map_refl]
  rfl

theorem metricHodgeStarZeroForm4_apply_eq_zero {α : DifferentialForm I M 0} {x : M}
    (hα : α x = 0) : metricHodgeStarZeroForm4 g o α x = 0 := by
  rw [metricHodgeStarZeroForm4_naturalAt g g o o (ContinuousLinearEquiv.refl ℝ _)
    (fun _ _ => rfl) (np_refl_or o x) 0 α (by rw [hα]; rfl), map_zero]
  rfl

theorem metricHodgeStarOneForm_apply_eq_zero {α : DifferentialForm I M 1} {x : M}
    (hα : α x = 0) : metricHodgeStarOneForm g o α x = 0 := by
  rw [metricHodgeStarOneForm_naturalAt g g o o (ContinuousLinearEquiv.refl ℝ _)
    (fun _ _ => rfl) (np_refl_or o x) 0 α (by rw [hα]; rfl), map_zero]
  rfl

theorem metricHodgeStarTwoForm_apply_eq_zero {α : DifferentialForm I M 2} {x : M}
    (hα : α x = 0) : metricHodgeStarTwoForm g o α x = 0 := by
  rw [metricHodgeStarTwoForm_naturalAt g g o o (ContinuousLinearEquiv.refl ℝ _)
    (fun _ _ => rfl) (np_refl_or o x) 0 α (by rw [hα]; rfl), map_zero]
  rfl

theorem metricHodgeStarThreeForm_apply_eq_zero {α : DifferentialForm I M 3} {x : M}
    (hα : α x = 0) : metricHodgeStarThreeForm g o α x = 0 := by
  rw [metricHodgeStarThreeForm_naturalAt g g o o (ContinuousLinearEquiv.refl ℝ _)
    (fun _ _ => rfl) (np_refl_or o x) 0 α (by rw [hα]; rfl), map_zero]
  rfl

theorem metricHodgeStarFourForm_apply_eq_zero {α : DifferentialForm I M 4} {x : M}
    (hα : α x = 0) : metricHodgeStarFourForm g o α x = 0 := by
  rw [metricHodgeStarFourForm_naturalAt g g o o (ContinuousLinearEquiv.refl ℝ _)
    (fun _ _ => rfl) (np_refl_or o x) 0 α (by rw [hα]; rfl), map_zero]
  rfl

end StarZero

end IndexTheory
