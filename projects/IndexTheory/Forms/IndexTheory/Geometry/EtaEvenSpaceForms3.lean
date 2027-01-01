import IndexTheory.Geometry.EtaEven3
import IndexTheory.Geometry.OrientedOrthogonalSphereQuotient
import IndexTheory.Topology.SphericalCotangentDefect
import IndexTheory.Geometry.EtaEvenRoundSphere3
import IndexTheory.Geometry.OddSignatureKernelBetti3
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalIterCov

/-!
# Even eta invariants of round spherical space forms

* An orientation-reversing isometry of a closed oriented Riemannian three-manifold makes the
  spectrum of the even-form odd signature operator `B` symmetric, so `η_even = 0`.
* A linear isometry `R` of `ℝ⁴` normalizing `ρ(Γ)` descends to a diffeomorphism of the space
  form `S³/Γ` (`orthogonalSphereQuotientManifold`), an isometry of the descended round metric,
  orientation-reversing when `det R = -1`; for such amphichiral space forms `η_even = 0`.
* Unit sectional curvature gives the two-form curvature potential `W = 2`, hence `ker Δ₂ = 0`
  (Bochner) and, on a connected manifold, `ker B = ℝ·(1, 0)`. The round metric on every `S³/Γ`
  has unit curvature (the covering projection is a local isometry), so `dim ker B = 1` and
  `η̄_even(S³/Γ) = (η_even(S³/Γ) + 1)/2`.
* For `ℝP³ = S³/{±1}`: `η_even = 0 = cotangentDefect`, `η̄_even = 1/2`.
-/

noncomputable section
open Bundle Manifold DifferentialGeometry DifferentialGeometry.DifferentialForm
open scoped Manifold ContDiff BigOperators RealInnerProductSpace

namespace IndexTheory

/-! ### Spectral symmetry from an orientation-reversing isometry -/

section ReversingIsometry
open IndexTheory.SpectralEta Module
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [I.Boundaryless]

private theorem eta_evenSig_symm4 (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (u v : DifferentialForm I M 0 × DifferentialForm I M 2) :
    inner ℝ (evenFormToL2 g (evenSignatureOperator3 g o u)) (evenFormToL2 g v) =
      inner ℝ (evenFormToL2 g u) (evenFormToL2 g (evenSignatureOperator3 g o v)) := by
  rw [inner_evenFormToL2, inner_evenFormToL2]
  exact evenSignatureOperator3_symmetric g o u v

/-- Pullback of even forms by a smooth map. -/
private def eta_evenPull (f : M → M) (hf : ContMDiff I I ∞ f) :
    (DifferentialForm I M 0 × DifferentialForm I M 2) →ₗ[ℝ]
      (DifferentialForm I M 0 × DifferentialForm I M 2) :=
  LinearMap.prodMap (DifferentialForm.pullbackLinearMap f hf 0)
    (DifferentialForm.pullbackLinearMap f hf 2)

omit [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] [I.Boundaryless] in
private theorem eta_evenPull_injective (f : M ≃ₘ⟮I, I⟯ M) :
    Function.Injective (eta_evenPull f f.contMDiff) := by
  have hinv {k : ℕ} (α : DifferentialForm I M k) :
      pullback f.symm f.symm.contMDiff (pullback f f.contMDiff α) = α := by
    rw [← pullback_comp]
    have hid : (⇑f ∘ ⇑f.symm : M → M) = id := funext f.apply_symm_apply
    have key : ∀ (φ : M → M) (hφ : ContMDiff I I ∞ φ), φ = id → pullback φ hφ α = α := by
      rintro φ hφ rfl
      exact pullback_id α
    exact key _ _ hid
  intro u v huv
  have h1 := congrArg Prod.fst huv
  have h2 := congrArg Prod.snd huv
  change pullback f f.contMDiff u.1 = pullback f f.contMDiff v.1 at h1
  change pullback f f.contMDiff u.2 = pullback f f.contMDiff v.2 at h2
  refine Prod.ext ?_ ?_
  · rw [← hinv u.1, h1, hinv]
  · rw [← hinv u.2, h2, hinv]

/-- **Spectral symmetry.** If a closed oriented Riemannian three-manifold has an
orientation-reversing isometry, the spectrum of `B` is symmetric with multiplicities. -/
theorem exists_equiv_neg_evenSigEigenvalue_of_reversing_isometry
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3) (f : M ≃ₘ⟮I, I⟯ M)
    (hiso : ∀ x v w, g.inner (f x) (mfderiv I I f x v) (mfderiv I I f x w) = g.inner x v w)
    (hrev : ∀ x, Orientation.map (Fin 3)
      ((f.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
        (o.orientation x) = -o.orientation (f x)) :
    ∃ e : evenSigIdx g o ≃ evenSigIdx g o,
      ∀ i, evenSigEigenvalue g o (e i) = -evenSigEigenvalue g o i := by
  classical
  set lam := evenSigEigenvalue g o
  set B := evenSignatureOperator3 g o
  set P := eta_evenPull f f.contMDiff
  have hspec := evenSigEigenvalue_spec g o
  have hfr (μ : ℝ) := finrank_eigen_eq_card (evenFormToL2 g) (evenFormToL2_injective g)
    B (eta_evenSig_symm4 g o) (evenSigBasis g o) (evenSigForm g o) lam hspec.1 hspec.2.1 μ
    (evenSigEigenvalue_fiber_finite g o μ)
  have hanti (u : DifferentialForm I M 0 × DifferentialForm I M 2) : B (P u) = -P (B u) :=
    evenSignatureOperator3_pullback_of_reverses g g o o f.contMDiff f.isLocalDiffeomorph
      hiso hrev u
  have hmem (μ : ℝ) (u) (hu : u ∈ LinearMap.ker (B - μ • LinearMap.id)) :
      P u ∈ LinearMap.ker (B - (-μ) • LinearMap.id) := by
    have hBu : B u = μ • u := by
      have := LinearMap.mem_ker.mp hu
      rw [LinearMap.sub_apply] at this
      simpa [sub_eq_zero] using this
    rw [LinearMap.mem_ker, LinearMap.sub_apply, hanti, hBu, map_smul]
    simp
  have hle (μ : ℝ) : finrank ℝ (LinearMap.ker (B - μ • LinearMap.id)) ≤
      finrank ℝ (LinearMap.ker (B - (-μ) • LinearMap.id)) := by
    have := (hfr (-μ)).1
    let F : LinearMap.ker (B - μ • LinearMap.id) →ₗ[ℝ] LinearMap.ker (B - (-μ) • LinearMap.id) :=
      P.restrict (fun u hu => hmem μ u hu)
    refine LinearMap.finrank_le_finrank_of_injective (f := F) fun u v huv => ?_
    exact Subtype.ext (eta_evenPull_injective f (congrArg Subtype.val huv))
  have hcard : ∀ μ, Nat.card {i // lam i = μ} =
      finrank ℝ (LinearMap.ker (B - μ • LinearMap.id)) := fun μ => (hfr μ).2.symm
  have heq : ∀ μ, {i // -lam i = μ} ≃ {i // lam i = μ} := by
    intro μ
    have e1 : {i // -lam i = μ} ≃ {i // lam i = -μ} :=
      Equiv.subtypeEquivRight fun i => by constructor <;> intro h <;> linarith
    have h1 : Finite {i // lam i = -μ} := (evenSigEigenvalue_fiber_finite g o (-μ)).to_subtype
    have h2 : Finite {i // lam i = μ} := (evenSigEigenvalue_fiber_finite g o μ).to_subtype
    have hc : Nat.card {i // lam i = -μ} = Nat.card {i // lam i = μ} := by
      rw [hcard, hcard]
      have a := hle μ
      have b := hle (-μ)
      rw [neg_neg] at b
      omega
    exact e1.trans ((Finite.equivFin _).trans ((finCongr hc).trans (Finite.equivFin _).symm))
  exact ⟨Equiv.ofFiberEquiv heq, fun i => Equiv.ofFiberEquiv_map heq i⟩

/-- **`η_even = 0` in the presence of an orientation-reversing isometry.** -/
theorem etaEven_eq_zero_of_reversing_isometry
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3) (f : M ≃ₘ⟮I, I⟯ M)
    (hiso : ∀ x v w, g.inner (f x) (mfderiv I I f x v) (mfderiv I I f x w) = g.inner x v w)
    (hrev : ∀ x, Orientation.map (Fin 3)
      ((f.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
        (o.orientation x) = -o.orientation (f x)) :
    etaEven g o = 0 := by
  obtain ⟨e, he⟩ := exists_equiv_neg_evenSigEigenvalue_of_reversing_isometry g o f hiso hrev
  exact spectralEtaZero_eq_zero_of_symm _ e he

/-- With an orientation-reversing isometry, `η̄_even = h / 2`. -/
theorem reducedEtaEven_eq_of_reversing_isometry
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3) (f : M ≃ₘ⟮I, I⟯ M)
    (hiso : ∀ x v w, g.inner (f x) (mfderiv I I f x v) (mfderiv I I f x w) = g.inner x v w)
    (hrev : ∀ x, Orientation.map (Fin 3)
      ((f.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
        (o.orientation x) = -o.orientation (f x)) :
    reducedEtaEven g o = (kernelDimEven g o : ℂ) / 2 := by
  obtain ⟨e, he⟩ := exists_equiv_neg_evenSigEigenvalue_of_reversing_isometry g o f hiso hrev
  exact reducedSpectralEtaZero_of_symm _ e he

end ReversingIsometry

/-! ### Descending maps through a surjective local diffeomorphism -/

/-- A map `φ` with `φ ∘ p` smooth, for `p` a surjective local diffeomorphism, is smooth. -/
theorem contMDiff_of_comp_eq_of_isLocalDiffeomorph
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]
    {J : ModelWithCorners ℝ F G}
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] {G' : Type*} [TopologicalSpace G']
    {K : ModelWithCorners ℝ F' G'}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
    {N' : Type*} [TopologicalSpace N'] [ChartedSpace G' N']
    {p : M → N} (hp : IsLocalDiffeomorph I J ∞ p) (hsurj : Function.Surjective p)
    {φ : N → N'} {ψ : M → N'} (hψ : ContMDiff I K ∞ ψ) (hcomp : φ ∘ p = ψ) :
    ContMDiff J K ∞ φ := by
  intro q
  obtain ⟨x, rfl⟩ := hsurj q
  have hpx := hp x
  have hψs : ContMDiffAt J K ∞ (ψ ∘ hpx.localInverse) (p x) := by
    refine ContMDiffAt.comp (p x) ?_ hpx.contMDiffAt_localInverse
    rw [hpx.localInverse_left_inv hpx.localInverse_mem_target]
    exact hψ.contMDiffAt
  refine hψs.congr_of_eventuallyEq ?_
  filter_upwards [hpx.localInverse_eventuallyEq_right] with y hy
  rw [← hcomp]
  exact (congrArg φ hy).symm

/-! ### Linear isometries of the round sphere -/

section SphereIsometry
open Metric DifferentialGeometry.Geometry DifferentialGeometry.Topology

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S3" => sphere (0 : E4) 1
private instance etaQFact : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by simp⟩

/-- A linear isometry of `ℝ⁴` restricts to an isometry of the round three-sphere. -/
theorem sphereDiffeo_roundMetric_isometry (R : E4 ≃ₗᵢ[ℝ] E4) (x : S3)
    (v w : TangentSpace (𝓡 3) x) :
    (roundMetric (E := E4) (n := 3)).inner (sphereDiffeo (n := 3) R x)
        (mfderiv (𝓡 3) (𝓡 3) (sphereDiffeo (n := 3) R) x v)
        (mfderiv (𝓡 3) (𝓡 3) (sphereDiffeo (n := 3) R) x w) =
      (roundMetric (E := E4) (n := 3)).inner x v w := by
  rw [← Diffeomorph.pullbackMetric_inner, pullbackMetric_round_eq (n := 3) R]

/-- A linear isometry of determinant `-1` reverses the outward orientation of the sphere. -/
theorem sphereDiffeo_reverses (R : E4 ≃ₗᵢ[ℝ] E4)
    (hR : LinearMap.det (R.toLinearEquiv : E4 →ₗ[ℝ] E4) = -1) (x : S3) :
    Orientation.map (Fin 3)
      (((sphereDiffeo (n := 3) R).isLocalDiffeomorph x).mfderivToContinuousLinearEquiv
        (by simp)).toLinearEquiv ((sphereOrientation 3 (by decide)).orientation x) =
      -(sphereOrientation 3 (by decide)).orientation (sphereDiffeo (n := 3) R x) := by
  set o := sphereOrientation 3 (by decide)
  have hcard : Fintype.card (Fin 3) = Module.finrank ℝ (TangentSpace (𝓡 3) x) := by
    change 3 = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))
    simp
  set b := (o.orientation x).someBasis hcard
  have hb : b.orientation = o.orientation x := Orientation.someBasis_orientation _ _
  have hpos : 0 < sphereOutwardDeterminant 3 x b :=
    (sphereOrientation_characterization 3 (by decide) x b).mp hb
  let Ld := ((sphereDiffeo (n := 3) R).mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv
  have hdet := sphereOutwardDeterminant_sphereDiffeo R x b
  rw [hR] at hdet
  have hne : (b.map Ld).orientation ≠ o.orientation (sphereDiffeo (n := 3) R x) := by
    intro h
    have := (sphereOrientation_characterization 3 (by decide) _ (b.map Ld)).mp h
    change 0 < sphereOutwardDeterminant 3 (sphereDiffeo (n := 3) R x) (b.map Ld) at this
    rw [hdet] at this
    linarith
  have hL : (((sphereDiffeo (n := 3) R).isLocalDiffeomorph x).mfderivToContinuousLinearEquiv
      (by simp)).toLinearEquiv = Ld := LinearEquiv.ext fun _ => rfl
  rw [← hb, ← Module.Basis.orientation_map, hL]
  rcases (b.map Ld).orientation_eq_or_eq_neg (o.orientation (sphereDiffeo (n := 3) R x)) with
    h | h
  · exact absurd h.symm hne
  · rw [h]
    exact (neg_neg (b.map Ld).orientation).symm

end SphereIsometry

/-! ### Normalizing isometries descend to the space form -/

section QuotientIsometry
open Metric DifferentialGeometry.Geometry DifferentialGeometry.Topology

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S3" => sphere (0 : E4) 1
private instance etaQFact' : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by simp⟩

variable {Γ : Type*} [Group Γ] [Finite Γ]
variable (ρ : Γ →* (E4 ≃ₗᵢ[ℝ] E4))
  (hdet : ∀ a, LinearMap.det (ρ a).toLinearEquiv.toLinearMap = 1)
  (hfree : ∀ a : Γ, ∀ x : S3, ρ a (x : E4) = x → a = 1)

private theorem eta_projection_sphereDiffeo (R : E4 ≃ₗᵢ[ℝ] E4)
    (hR : ∀ a, ∃ b, ∀ x : E4, R (ρ a x) = ρ b (R x)) {x y : S3}
    (h : orthogonalSphereProjection ρ hdet hfree x = orthogonalSphereProjection ρ hdet hfree y) :
    orthogonalSphereProjection ρ hdet hfree (sphereDiffeo (n := 3) R x) =
      orthogonalSphereProjection ρ hdet hfree (sphereDiffeo (n := 3) R y) := by
  obtain ⟨a, ha⟩ := (orthogonalSphereProjection_eq_iff ρ hdet hfree x y).mp h
  obtain ⟨b, hb⟩ := hR a
  refine (orthogonalSphereProjection_eq_iff ρ hdet hfree _ _).mpr ⟨b, ?_⟩
  rw [sphereDiffeo_coe, sphereDiffeo_coe, ← hb, ha]

/-- The self-map of the space form `S³/Γ` induced by a linear isometry `R` of `ℝ⁴`
(well defined when `R` normalizes `ρ(Γ)`). -/
def orthogonalSphereQuotientMap (R : E4 ≃ₗᵢ[ℝ] E4) :
    (orthogonalSphereQuotientManifold ρ hdet hfree).Carrier →
      (orthogonalSphereQuotientManifold ρ hdet hfree).Carrier :=
  fun q => orthogonalSphereProjection ρ hdet hfree (sphereDiffeo (n := 3) R
    (Function.surjInv (orthogonalSphereProjection_surjective ρ hdet hfree) q))

/-- The induced map covers `R`. -/
theorem orthogonalSphereQuotientMap_projection (R : E4 ≃ₗᵢ[ℝ] E4)
    (hR : ∀ a, ∃ b, ∀ x : E4, R (ρ a x) = ρ b (R x)) (x : S3) :
    orthogonalSphereQuotientMap ρ hdet hfree R (orthogonalSphereProjection ρ hdet hfree x) =
      orthogonalSphereProjection ρ hdet hfree (sphereDiffeo (n := 3) R x) :=
  eta_projection_sphereDiffeo ρ hdet hfree R hR
    (Function.surjInv_eq (orthogonalSphereProjection_surjective ρ hdet hfree) _)

omit [Finite Γ] in
private theorem eta_symm_normalizes (R : E4 ≃ₗᵢ[ℝ] E4)
    (hR' : ∀ b, ∃ a, ∀ x : E4, R (ρ a x) = ρ b (R x)) :
    ∀ b, ∃ a, ∀ x : E4, R.symm (ρ b x) = ρ a (R.symm x) := by
  intro b
  obtain ⟨a, ha⟩ := hR' b
  refine ⟨a, fun y => ?_⟩
  have h := ha (R.symm y)
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  rw [← h, LinearIsometryEquiv.symm_apply_apply]

private theorem eta_quotientMap_contMDiff (R : E4 ≃ₗᵢ[ℝ] E4)
    (hR : ∀ a, ∃ b, ∀ x : E4, R (ρ a x) = ρ b (R x)) :
    ContMDiff (𝓡 3) (𝓡 3) ∞ (orthogonalSphereQuotientMap ρ hdet hfree R) :=
  contMDiff_of_comp_eq_of_isLocalDiffeomorph
    (orthogonalSphereProjection_isLocalDiffeomorph ρ hdet hfree)
    (orthogonalSphereProjection_surjective ρ hdet hfree)
    ((orthogonalSphereProjection_isLocalDiffeomorph ρ hdet hfree).contMDiff.comp
      (sphereDiffeo (n := 3) R).contMDiff)
    (funext fun x => orthogonalSphereQuotientMap_projection ρ hdet hfree R hR x)

/-- **Descended isometry.** A linear isometry `R` of `ℝ⁴` with `R ρ(Γ) R⁻¹ = ρ(Γ)` induces a
diffeomorphism of the space form `S³/Γ`. -/
def orthogonalSphereQuotientDiffeo (R : E4 ≃ₗᵢ[ℝ] E4)
    (hR : ∀ a, ∃ b, ∀ x : E4, R (ρ a x) = ρ b (R x))
    (hR' : ∀ b, ∃ a, ∀ x : E4, R (ρ a x) = ρ b (R x)) :
    (orthogonalSphereQuotientManifold ρ hdet hfree).Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯
      (orthogonalSphereQuotientManifold ρ hdet hfree).Carrier where
  toFun := orthogonalSphereQuotientMap ρ hdet hfree R
  invFun := orthogonalSphereQuotientMap ρ hdet hfree R.symm
  left_inv q := by
    obtain ⟨x, rfl⟩ := orthogonalSphereProjection_surjective ρ hdet hfree q
    rw [orthogonalSphereQuotientMap_projection ρ hdet hfree R hR,
      orthogonalSphereQuotientMap_projection ρ hdet hfree R.symm (eta_symm_normalizes ρ R hR')]
    congr 1
    apply Subtype.ext
    rw [sphereDiffeo_coe, sphereDiffeo_coe, LinearIsometryEquiv.symm_apply_apply]
  right_inv q := by
    obtain ⟨x, rfl⟩ := orthogonalSphereProjection_surjective ρ hdet hfree q
    rw [orthogonalSphereQuotientMap_projection ρ hdet hfree R.symm (eta_symm_normalizes ρ R hR'),
      orthogonalSphereQuotientMap_projection ρ hdet hfree R hR]
    congr 1
    apply Subtype.ext
    rw [sphereDiffeo_coe, sphereDiffeo_coe, LinearIsometryEquiv.apply_symm_apply]
  contMDiff_toFun := eta_quotientMap_contMDiff ρ hdet hfree R hR
  contMDiff_invFun := eta_quotientMap_contMDiff ρ hdet hfree R.symm (eta_symm_normalizes ρ R hR')

private theorem eta_quotientDiffeo_chain (R : E4 ≃ₗᵢ[ℝ] E4)
    (hR : ∀ a, ∃ b, ∀ x : E4, R (ρ a x) = ρ b (R x))
    (hR' : ∀ b, ∃ a, ∀ x : E4, R (ρ a x) = ρ b (R x)) (x : S3) (v : TangentSpace (𝓡 3) x) :
    mfderiv (𝓡 3) (𝓡 3) (orthogonalSphereQuotientDiffeo ρ hdet hfree R hR hR')
        (orthogonalSphereProjection ρ hdet hfree x)
        (mfderiv (𝓡 3) (𝓡 3) (orthogonalSphereProjection ρ hdet hfree) x v) =
      mfderiv (𝓡 3) (𝓡 3) (orthogonalSphereProjection ρ hdet hfree)
        (sphereDiffeo (n := 3) R x)
        (mfderiv (𝓡 3) (𝓡 3) (sphereDiffeo (n := 3) R) x v) := by
  have hp := orthogonalSphereProjection_isLocalDiffeomorph ρ hdet hfree
  have hcomp : (orthogonalSphereQuotientDiffeo ρ hdet hfree R hR hR' :
      (orthogonalSphereQuotientManifold ρ hdet hfree).Carrier →
        (orthogonalSphereQuotientManifold ρ hdet hfree).Carrier) ∘
        orthogonalSphereProjection ρ hdet hfree =
      orthogonalSphereProjection ρ hdet hfree ∘ sphereDiffeo (n := 3) R :=
    funext fun y => orthogonalSphereQuotientMap_projection ρ hdet hfree R hR y
  rw [← mfderiv_comp_apply x ((orthogonalSphereQuotientDiffeo ρ hdet hfree R hR hR').mdifferentiable
      (by simp) _) (hp.mdifferentiable (by simp) _) v,
    ← mfderiv_comp_apply x (hp.mdifferentiable (by simp) _)
      ((sphereDiffeo (n := 3) R).mdifferentiable (by simp) _) v, hcomp]

/-- The descended map is an isometry of the descended round metric. -/
theorem orthogonalSphereQuotientDiffeo_isometry (R : E4 ≃ₗᵢ[ℝ] E4)
    (hR : ∀ a, ∃ b, ∀ x : E4, R (ρ a x) = ρ b (R x))
    (hR' : ∀ b, ∃ a, ∀ x : E4, R (ρ a x) = ρ b (R x))
    (q : (orthogonalSphereQuotientManifold ρ hdet hfree).Carrier) (v w : TangentSpace (𝓡 3) q) :
    (orientedOrthogonalSphereRoundMetric ρ hdet hfree).inner
        (orthogonalSphereQuotientDiffeo ρ hdet hfree R hR hR' q)
        (mfderiv (𝓡 3) (𝓡 3) (orthogonalSphereQuotientDiffeo ρ hdet hfree R hR hR') q v)
        (mfderiv (𝓡 3) (𝓡 3) (orthogonalSphereQuotientDiffeo ρ hdet hfree R hR hR') q w) =
      (orientedOrthogonalSphereRoundMetric ρ hdet hfree).inner q v w := by
  have hp := orthogonalSphereProjection_isLocalDiffeomorph ρ hdet hfree
  obtain ⟨x, rfl⟩ := orthogonalSphereProjection_surjective ρ hdet hfree q
  let L := hp.mfderivToContinuousLinearEquiv (by simp) x
  have hv : v = mfderiv (𝓡 3) (𝓡 3) (orthogonalSphereProjection ρ hdet hfree) x (L.symm v) :=
    (L.apply_symm_apply v).symm
  have hw : w = mfderiv (𝓡 3) (𝓡 3) (orthogonalSphereProjection ρ hdet hfree) x (L.symm w) :=
    (L.apply_symm_apply w).symm
  have hround := localPullMetric_orientedOrthogonalSphereRoundMetric ρ hdet hfree
  have hpt : orthogonalSphereQuotientDiffeo ρ hdet hfree R hR hR'
      (orthogonalSphereProjection ρ hdet hfree x) =
      orthogonalSphereProjection ρ hdet hfree (sphereDiffeo (n := 3) R x) :=
    orthogonalSphereQuotientMap_projection ρ hdet hfree R hR x
  rw [hv, hw, eta_quotientDiffeo_chain, eta_quotientDiffeo_chain, hpt,
    ← localPullMetric_inner (orientedOrthogonalSphereRoundMetric ρ hdet hfree)
      (orthogonalSphereProjection ρ hdet hfree) hp (sphereDiffeo (n := 3) R x),
    ← localPullMetric_inner (orientedOrthogonalSphereRoundMetric ρ hdet hfree)
      (orthogonalSphereProjection ρ hdet hfree) hp x, hround,
    sphereDiffeo_roundMetric_isometry]

/-- A descended map of determinant `-1` reverses the orientation of the space form. -/
theorem orthogonalSphereQuotientDiffeo_reverses (R : E4 ≃ₗᵢ[ℝ] E4)
    (hR : ∀ a, ∃ b, ∀ x : E4, R (ρ a x) = ρ b (R x))
    (hR' : ∀ b, ∃ a, ∀ x : E4, R (ρ a x) = ρ b (R x))
    (hRdet : LinearMap.det (R.toLinearEquiv : E4 →ₗ[ℝ] E4) = -1)
    (q : (orthogonalSphereQuotientManifold ρ hdet hfree).Carrier) :
    Orientation.map (Fin 3)
      (((orthogonalSphereQuotientDiffeo ρ hdet hfree R hR hR').isLocalDiffeomorph q).mfderivToContinuousLinearEquiv
        (by simp)).toLinearEquiv
        ((orthogonalSphereQuotientManifold ρ hdet hfree).orientation.orientation q) =
      -(orthogonalSphereQuotientManifold ρ hdet hfree).orientation.orientation
        (orthogonalSphereQuotientDiffeo ρ hdet hfree R hR hR' q) := by
  have hp := orthogonalSphereProjection_isLocalDiffeomorph ρ hdet hfree
  obtain ⟨x, rfl⟩ := orthogonalSphereProjection_surjective ρ hdet hfree q
  let F := orthogonalSphereQuotientDiffeo ρ hdet hfree R hR hR'
  let LF := ((F.isLocalDiffeomorph (orthogonalSphereProjection ρ hdet hfree x)).mfderivToContinuousLinearEquiv
    (by simp)).toLinearEquiv
  let Lp := (hp.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv
  let Lp' := (hp.mfderivToContinuousLinearEquiv (by simp) (sphereDiffeo (n := 3) R x)).toLinearEquiv
  let LR := (((sphereDiffeo (n := 3) R).isLocalDiffeomorph x).mfderivToContinuousLinearEquiv
    (by simp)).toLinearEquiv
  have hlin : Lp.trans LF = LR.trans Lp' := by
    apply LinearEquiv.ext
    intro v
    exact eta_quotientDiffeo_chain ρ hdet hfree R hR hR' x v
  have hpt : F (orthogonalSphereProjection ρ hdet hfree x) =
      orthogonalSphereProjection ρ hdet hfree (sphereDiffeo (n := 3) R x) :=
    orthogonalSphereQuotientMap_projection ρ hdet hfree R hR x
  change Orientation.map (Fin 3) LF _ = _
  rw [← orthogonalSphereProjection_positive ρ hdet hfree x, hpt,
    ← orthogonalSphereProjection_positive ρ hdet hfree (sphereDiffeo (n := 3) R x)]
  erw [DifferentialGeometry.VectorBundle.map_orientation_trans_between, hlin,
    ← DifferentialGeometry.VectorBundle.map_orientation_trans_between]
  rw [sphereDiffeo_reverses R hRdet x, Orientation.map_neg]

/-- **`η_even(S³/Γ) = 0` for an amphichiral space form.** If an orientation-reversing linear
isometry `R` of `ℝ⁴` normalizes `ρ(Γ)`, the even eta invariant of the round space form vanishes. -/
theorem etaEven_orthogonalSphereQuotient_eq_zero (R : E4 ≃ₗᵢ[ℝ] E4)
    (hR : ∀ a, ∃ b, ∀ x : E4, R (ρ a x) = ρ b (R x))
    (hR' : ∀ b, ∃ a, ∀ x : E4, R (ρ a x) = ρ b (R x))
    (hRdet : LinearMap.det (R.toLinearEquiv : E4 →ₗ[ℝ] E4) = -1) :
    etaEven (orientedOrthogonalSphereRoundMetric ρ hdet hfree)
      (orthogonalSphereQuotientManifold ρ hdet hfree).orientation = 0 :=
  etaEven_eq_zero_of_reversing_isometry _ _ (orthogonalSphereQuotientDiffeo ρ hdet hfree R hR hR')
    (orthogonalSphereQuotientDiffeo_isometry ρ hdet hfree R hR hR')
    (orthogonalSphereQuotientDiffeo_reverses ρ hdet hfree R hR hR' hRdet)

end QuotientIsometry

/-! ### Unit sectional curvature: `W = 2`, `ker B = constants`, `h = 1` -/

section UnitCurvature
open Module DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Curvature
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]

/-- `g` has constant sectional curvature `1`:
`Rm(X, Y, Z, W) = g(Y, Z) g(X, W) - g(X, Z) g(Y, W)` at every point. -/
def HasUnitSectionalCurvature (g : SmoothRiemannianMetric I M) : Prop :=
  ∀ y (X Y Z W : TangentSpace I y), metricRm04At g y ![X, Y, Z, W] =
    g.inner y Y Z * g.inner y X W - g.inner y X Z * g.inner y Y W

omit [T2Space M] [CompactSpace M] in
private theorem eta_rm04_basis_of_unit {g : SmoothRiemannianMetric I M}
    (hK : HasUnitSectionalCurvature g) (y : M) {ι : Type*} [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I y))
    (hON : ∀ i j, g.inner y (b i) (b j) = if i = j then 1 else 0) (p q i j : ι) :
    metricRm04At g y ![b p, b q, b i, b j] =
      (if q = i then 1 else 0) * (if p = j then 1 else 0) -
        (if p = i then 1 else 0) * (if q = j then 1 else 0) := by
  rw [hK, hON, hON, hON, hON]

omit [CompactSpace M] in
private theorem eta_ricci_basis_of_unit {g : SmoothRiemannianMetric I M}
    (hK : HasUnitSectionalCurvature g) (hE : finrank ℝ E = 3) (y : M)
    (b : Module.Basis (Fin (finrank ℝ (TangentSpace I y))) ℝ (TangentSpace I y))
    (hON : ∀ i j, g.inner y (b i) (b j) = if i = j then 1 else 0)
    (p q : Fin (finrank ℝ (TangentSpace I y))) :
    metricRicciAt g y ![b p, b q] = 2 * (if p = q then 1 else 0) := by
  have hLower := rm04LowersRm13At_of_realizes g (metricCov g) (metricRm13 g)
    (metricRm04 g) (metricCurvatureSections g).rm13Realizes
    (metricCurvatureSections g).rm04Realizes y
  have hvec (a b' c d : TangentSpace I y) : vec4 a b' c d = ![a, b', c, d] := by
    funext z; fin_cases z <;> rfl
  have hvec2 (u v : TangentSpace I y) : vec2 u v = ![u, v] := by
    funext z; fin_cases z <;> rfl
  have h := ricci_diag_eq_sum_rm04_diag_of_orthonormal g b (metricRicci g)
    (metricRm13 g) (metricRm04 g) (metricCurvatureSections g).ricciRealizes hLower hON p q
  simp only [metricRm04_apply, metricRicci_apply, hvec2, hvec] at h
  have hcard : finrank ℝ (TangentSpace I y) = 3 := hE
  rw [h, Finset.sum_congr rfl fun a _ => eta_rm04_basis_of_unit hK y b hON a p q a]
  simp [Finset.sum_sub_distrib, hcard]
  split_ifs <;> norm_num

omit [CompactSpace M] in
/-- Under unit sectional curvature in dimension three, the two-form curvature potential is `2`. -/
theorem metricTwoFormCurvaturePotential_eq_two_smul_of_unit {g : SmoothRiemannianMetric I M}
    (hK : HasUnitSectionalCurvature g) (hE : finrank ℝ E = 3) (y : M)
    (a : TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ) :
    metricTwoFormCurvaturePotential g y a = (2 : ℝ) • a := by
  obtain ⟨b, hON⟩ := DifferentialGeometry.Tensor0SBundle.exists_orthonormal_basis g y
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  apply b.ext_alternating
  intro slots _
  have hs : (fun i : Fin 2 => b (slots i)) = ![b (slots 0), b (slots 1)] := by
    funext i; fin_cases i <;> rfl
  change metricTwoFormCurvaturePotential g y a (fun i => b (slots i)) =
    ((2 : ℝ) • a) (fun i => b (slots i))
  rw [hs, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    metricTwoFormCurvaturePotential_apply_orthonormal _ y b hON]
  simp_rw [eta_ricci_basis_of_unit hK hE y b hON, eta_rm04_basis_of_unit hK y b hON]
  have hsk : a ![b (slots 1), b (slots 0)] = -a ![b (slots 0), b (slots 1)] := by
    have h := a.map_swap (v := ![b (slots 0), b (slots 1)]) (i := (0 : Fin 2)) (j := 1)
      (by decide)
    have hv : (![b (slots 0), b (slots 1)] ∘ Equiv.swap 0 1) = ![b (slots 1), b (slots 0)] := by
      funext z; fin_cases z <;> rfl
    rw [hv] at h
    exact h
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, sub_mul,
    Finset.sum_sub_distrib]
  rw [hsk]
  ring

variable [I.Boundaryless]

/-- Under unit sectional curvature, `ker Δ₂ = 0` on a closed oriented three-manifold. -/
theorem ker_metricHodgeLaplacian3Two_eq_bot_of_unit {g : SmoothRiemannianMetric I M}
    (hK : HasUnitSectionalCurvature g) (o : ManifoldOrientation I M 3) :
    LinearMap.ker (metricHodgeLaplacian3Two g o) = ⊥ := by
  have hW (β : DifferentialForm I M 2) :
      smoothTwoFormCurvaturePotential g β = (2 : ℝ) • β := by
    apply ContMDiffSection.ext
    intro y
    rw [smoothTwoFormCurvaturePotential_apply,
      metricTwoFormCurvaturePotential_eq_two_smul_of_unit hK o.dimension_eq]
    rfl
  exact ker_metricHodgeLaplacian3Two_eq_bot_of_potential_ge g o two_pos fun β => by
    rw [hW, metricFormL2Inner_smul_left]

/-- Under unit sectional curvature on a connected closed oriented three-manifold,
`ker B` is spanned by the constant function `(1, 0)`. -/
theorem ker_evenSignatureOperator3_eq_span_of_unit [ConnectedSpace M]
    {g : SmoothRiemannianMetric I M} (hK : HasUnitSectionalCurvature g)
    (o : ManifoldOrientation I M 3) :
    LinearMap.ker (evenSignatureOperator3 g o) =
      Submodule.span ℝ {((oneZeroForm : DifferentialForm I M 0), (0 : DifferentialForm I M 2))} := by
  rw [ker_evenSignatureOperator3, ker_metricHodgeLaplacian3Two_eq_bot_of_unit hK o]
  apply le_antisymm
  · intro u hu
    rw [Submodule.mem_prod, LinearMap.mem_ker, Submodule.mem_bot,
      metricHodgeLaplacian3Zero_eq_zero_iff] at hu
    obtain ⟨c, hc⟩ := exists_eq_smul_oneZeroForm_of_exteriorDerivative_eq_zero u.1 hu.1
    refine Submodule.mem_span_singleton.mpr ⟨c, Prod.ext ?_ ?_⟩
    · exact hc.symm
    · rw [hu.2]
      exact smul_zero c
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    refine Submodule.mem_prod.mpr ⟨?_, Submodule.zero_mem _⟩
    rw [LinearMap.mem_ker, metricHodgeLaplacian3Zero_eq_zero_iff]
    exact exteriorDerivative_oneZeroForm (I := I) (M := M)

/-- **`h = 1` under unit sectional curvature** on a connected closed oriented three-manifold. -/
theorem kernelDimEven_eq_one_of_unit [ConnectedSpace M] {g : SmoothRiemannianMetric I M}
    (hK : HasUnitSectionalCurvature g) (o : ManifoldOrientation I M 3) :
    kernelDimEven g o = 1 := by
  rw [(kernelDimEven_eq_finrank g o).2, ker_evenSignatureOperator3_eq_span_of_unit hK o,
    finrank_span_singleton]
  intro h
  obtain ⟨pt⟩ := (inferInstance : Nonempty M)
  have h1 := congrArg (fun u : DifferentialForm I M 0 × DifferentialForm I M 2 =>
    DifferentialForm.toFunction u.1 pt) h
  simp only [oneZeroForm, DifferentialForm.toFunction_ofFunction] at h1
  exact one_ne_zero h1

/-- Under unit sectional curvature, `η̄_even = (η_even + 1) / 2`. -/
theorem reducedEtaEven_eq_of_unit [ConnectedSpace M] {g : SmoothRiemannianMetric I M}
    (hK : HasUnitSectionalCurvature g) (o : ManifoldOrientation I M 3) :
    reducedEtaEven g o = (etaEven g o + 1) / 2 := by
  have h := kernelDimEven_eq_one_of_unit hK o
  unfold kernelDimEven at h
  unfold reducedEtaEven etaEven
  rw [SpectralEta.reducedSpectralEtaZero, h, Nat.cast_one]

end UnitCurvature

/-! ### Space forms have unit curvature -/

section SpaceFormCurvature
open Metric DifferentialGeometry.Geometry DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Curvature

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S3" => sphere (0 : E4) 1
private instance etaQFact3 : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by simp⟩

/-- The round three-sphere has unit sectional curvature. -/
theorem hasUnitSectionalCurvature_roundMetric :
    HasUnitSectionalCurvature (roundMetric (E := E4) (n := 3)) := by
  intro x a b c d
  have hvec : (![a, b, c, d] : Fin 4 → TangentSpace (𝓡 3) x) = vec4 a b c d := by
    funext z; fin_cases z <;> rfl
  rw [hvec, PDE.RicciFlow.metricRm04At_inner]
  change (roundMetric (E := E4) (n := 3)).inner x
    (riemannOp (Geometry.Connection.LeviCivita (roundMetric (E := E4) (n := 3))) x a b c) d = _
  rw [round_riemann_one, map_sub, map_smul, map_smul]
  rfl

variable {Γ : Type*} [Group Γ] [Finite Γ]
variable (ρ : Γ →* (E4 ≃ₗᵢ[ℝ] E4))
  (hdet : ∀ a, LinearMap.det (ρ a).toLinearEquiv.toLinearMap = 1)
  (hfree : ∀ a : Γ, ∀ x : S3, ρ a (x : E4) = x → a = 1)

/-- The descended round metric on a space form `S³/Γ` has unit sectional curvature:
the covering projection is a local isometry from the round sphere. -/
theorem hasUnitSectionalCurvature_orientedOrthogonalSphereRoundMetric :
    HasUnitSectionalCurvature (orientedOrthogonalSphereRoundMetric ρ hdet hfree) := by
  intro q X Y Z W
  have hp := orthogonalSphereProjection_isLocalDiffeomorph ρ hdet hfree
  obtain ⟨x, rfl⟩ := orthogonalSphereProjection_surjective ρ hdet hfree q
  let L := hp.mfderivToContinuousLinearEquiv (by simp) x
  have hround := localPullMetric_orientedOrthogonalSphereRoundMetric ρ hdet hfree
  have key := DifferentialGeometry.Geometry.Tensor.metricRm04At_localPullMetric
    (orientedOrthogonalSphereRoundMetric ρ hdet hfree) (orthogonalSphereProjection ρ hdet hfree)
    hp x ![L.symm X, L.symm Y, L.symm Z, L.symm W]
  have hvec : (fun i => mfderiv (𝓡 3) (𝓡 3) (orthogonalSphereProjection ρ hdet hfree) x
      (![L.symm X, L.symm Y, L.symm Z, L.symm W] i)) = ![X, Y, Z, W] := by
    funext i; fin_cases i <;> exact L.apply_symm_apply _
  rw [hvec, hround, hasUnitSectionalCurvature_roundMetric] at key
  rw [← key]
  have hin (u v : TangentSpace (𝓡 3) (orthogonalSphereProjection ρ hdet hfree x)) :
      (orientedOrthogonalSphereRoundMetric ρ hdet hfree).inner
          (orthogonalSphereProjection ρ hdet hfree x) u v =
        (roundMetric (E := E4) (n := 3)).inner x (L.symm u) (L.symm v) := by
    rw [← hround, localPullMetric_inner]
    have e1 : mfderiv (𝓡 3) (𝓡 3) (orthogonalSphereProjection ρ hdet hfree) x (L.symm u) = u :=
      L.apply_symm_apply u
    have e2 : mfderiv (𝓡 3) (𝓡 3) (orthogonalSphereProjection ρ hdet hfree) x (L.symm v) = v :=
      L.apply_symm_apply v
    rw [e1, e2]
  rw [hin, hin, hin, hin]

/-- **`dim ker B = 1` on every round space form `S³/Γ`.** -/
theorem kernelDimEven_orthogonalSphereQuotient :
    kernelDimEven (orientedOrthogonalSphereRoundMetric ρ hdet hfree)
      (orthogonalSphereQuotientManifold ρ hdet hfree).orientation = 1 :=
  kernelDimEven_eq_one_of_unit
    (hasUnitSectionalCurvature_orientedOrthogonalSphereRoundMetric ρ hdet hfree) _

/-- **`η̄_even(S³/Γ) = (η_even(S³/Γ) + 1)/2`** for every round space form. -/
theorem reducedEtaEven_orthogonalSphereQuotient :
    reducedEtaEven (orientedOrthogonalSphereRoundMetric ρ hdet hfree)
        (orthogonalSphereQuotientManifold ρ hdet hfree).orientation =
      (etaEven (orientedOrthogonalSphereRoundMetric ρ hdet hfree)
        (orthogonalSphereQuotientManifold ρ hdet hfree).orientation + 1) / 2 :=
  reducedEtaEven_eq_of_unit
    (hasUnitSectionalCurvature_orientedOrthogonalSphereRoundMetric ρ hdet hfree) _

/-- For an amphichiral space form (normalized by an orientation-reversing isometry),
`η̄_even = 1/2`. -/
theorem reducedEtaEven_orthogonalSphereQuotient_eq_half (R : E4 ≃ₗᵢ[ℝ] E4)
    (hR : ∀ a, ∃ b, ∀ x : E4, R (ρ a x) = ρ b (R x))
    (hR' : ∀ b, ∃ a, ∀ x : E4, R (ρ a x) = ρ b (R x))
    (hRdet : LinearMap.det (R.toLinearEquiv : E4 →ₗ[ℝ] E4) = -1) :
    reducedEtaEven (orientedOrthogonalSphereRoundMetric ρ hdet hfree)
        (orthogonalSphereQuotientManifold ρ hdet hfree).orientation = 1 / 2 := by
  rw [reducedEtaEven_orthogonalSphereQuotient,
    etaEven_orthogonalSphereQuotient_eq_zero ρ hdet hfree R hR hR' hRdet, zero_add]

end SpaceFormCurvature

/-! ### The real projective space `ℝP³ = S³/{±1}` -/

section RealProjectiveSpace
open Metric DifferentialGeometry.Geometry DifferentialGeometry.Topology
open IndexTheory.SphericalCotangentDefect Quaternion

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S3" => sphere (0 : E4) 1
private instance etaQFact'' : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by simp⟩

/-- Each element of the order-two group `{±1} ⊂ SU(2)` acts on `ℝ⁴` by a real scalar. -/
theorem quaternionRightAction_cyclicRep_two_smul (a : Multiplicative (ZMod 2)) :
    ∃ c : ℝ, ∀ x : E4, (quaternionRightAction.comp (cyclicRep 2)) a x = c • x := by
  set u : ℍ := (cyclicRep 2 a : ℍ) with hu
  have hre : u.re ^ 2 = 1 := by
    rw [hu, cyclicRep_re]
    have e : 2 * Real.pi * (a.toAdd.val : ℝ) / ((2 : ℕ) : ℝ) = (a.toAdd.val : ℝ) * Real.pi := by
      push_cast
      ring
    rw [e]
    nlinarith [Real.sin_sq_add_cos_sq ((a.toAdd.val : ℝ) * Real.pi),
      Real.sin_nat_mul_pi a.toAdd.val]
  have hn : Quaternion.normSq u = 1 := by
    have h := Unitary.mul_star_self_of_mem (cyclicRep 2 a).2
    rw [Quaternion.self_mul_star] at h
    rw [hu]
    simpa using congrArg (fun q : ℍ => q.re) h
  rw [Quaternion.normSq_def'] at hn
  have hI : u.imI = 0 := by nlinarith [sq_nonneg u.imI, sq_nonneg u.imJ, sq_nonneg u.imK]
  have hJ : u.imJ = 0 := by nlinarith [sq_nonneg u.imI, sq_nonneg u.imJ, sq_nonneg u.imK]
  have hK : u.imK = 0 := by nlinarith [sq_nonneg u.imI, sq_nonneg u.imJ, sq_nonneg u.imK]
  have hcoe : u = ((u.re : ℝ) : ℍ) := by
    ext <;> simp [hI, hJ, hK]
  have hstar : star u = ((u.re : ℝ) : ℍ) := by
    conv_lhs => rw [hcoe]
    exact Quaternion.star_coe _
  refine ⟨u.re, fun x => ?_⟩
  change Quaternion.linearIsometryEquivTuple
    (Quaternion.linearIsometryEquivTuple.symm x * star u) = u.re • x
  rw [hstar, Quaternion.mul_coe_eq_smul, map_smul, LinearIsometryEquiv.apply_symm_apply]

private theorem eta_lineReflection4_commutes (a : Multiplicative (ZMod 2)) (x : E4) :
    lineReflection4 ((quaternionRightAction.comp (cyclicRep 2)) a x) =
      (quaternionRightAction.comp (cyclicRep 2)) a (lineReflection4 x) := by
  obtain ⟨c, hc⟩ := quaternionRightAction_cyclicRep_two_smul a
  rw [hc, hc, map_smul]

/-- **`η_even(ℝP³) = 0`** for the round metric on `S³/{±1}` and its quotient orientation:
the reflection of `ℝ⁴` commutes with `-1` and descends to an orientation-reversing isometry. -/
theorem etaEven_realProjectiveSpace :
    etaEven (orientedOrthogonalSphereRoundMetric (quaternionRightAction.comp (cyclicRep 2))
        (det_quaternionRightAction_comp (cyclicRep 2))
        (quaternionRightAction_comp_free (cyclicRep 2) (cyclicRep_injective 2)))
      (orthogonalSphereQuotientManifold (quaternionRightAction.comp (cyclicRep 2))
        (det_quaternionRightAction_comp (cyclicRep 2))
        (quaternionRightAction_comp_free (cyclicRep 2) (cyclicRep_injective 2))).orientation = 0 :=
  etaEven_orthogonalSphereQuotient_eq_zero _ _ _ lineReflection4
    (fun a => ⟨a, eta_lineReflection4_commutes a⟩) (fun b => ⟨b, eta_lineReflection4_commutes b⟩)
    det_lineReflection4

/-- **First verified instance of `η_even(S³/Γ) = cotangentDefect`:** for `Γ = {±1}`
(`ℝP³`), both sides vanish. -/
theorem etaEven_realProjectiveSpace_eq_cotangentDefect :
    etaEven (orientedOrthogonalSphereRoundMetric (quaternionRightAction.comp (cyclicRep 2))
        (det_quaternionRightAction_comp (cyclicRep 2))
        (quaternionRightAction_comp_free (cyclicRep 2) (cyclicRep_injective 2)))
      (orthogonalSphereQuotientManifold (quaternionRightAction.comp (cyclicRep 2))
        (det_quaternionRightAction_comp (cyclicRep 2))
        (quaternionRightAction_comp_free (cyclicRep 2) (cyclicRep_injective 2))).orientation =
      (cotangentDefect (quaternionRightAction.comp (cyclicRep 2)) : ℂ) := by
  rw [etaEven_realProjectiveSpace, cotangentDefect_cyclic_two, Complex.ofReal_zero]

/-- **`η̄_even(ℝP³) = 1/2`.** -/
theorem reducedEtaEven_realProjectiveSpace :
    reducedEtaEven (orientedOrthogonalSphereRoundMetric (quaternionRightAction.comp (cyclicRep 2))
        (det_quaternionRightAction_comp (cyclicRep 2))
        (quaternionRightAction_comp_free (cyclicRep 2) (cyclicRep_injective 2)))
      (orthogonalSphereQuotientManifold (quaternionRightAction.comp (cyclicRep 2))
        (det_quaternionRightAction_comp (cyclicRep 2))
        (quaternionRightAction_comp_free (cyclicRep 2) (cyclicRep_injective 2))).orientation =
      1 / 2 :=
  reducedEtaEven_orthogonalSphereQuotient_eq_half _ _ _ lineReflection4
    (fun a => ⟨a, eta_lineReflection4_commutes a⟩) (fun b => ⟨b, eta_lineReflection4_commutes b⟩)
    det_lineReflection4

end RealProjectiveSpace

end IndexTheory
