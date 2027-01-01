import IndexTheory.Index.CircleQuotientCollar
import IndexTheory.Index.ConeEndBoundary
import Mathlib.Tactic.Linter

/-!
# A proper collar from a radial graph structure

Let a compact Hausdorff space `Y` carry a continuous circle action. Suppose that near a
radius `r > 0` it carries a *radial graph structure* over the unit sphere `S(K)` of a
finite-dimensional complex normed space:
- an equivariant continuous parametrization `par : [r, 2r) × S(K) → Y`;
- an open region `G` containing its image;
- a radius `rad` and an angle `ang`, continuous where needed, with
  `rad (par (s, v)) = s` and `ang (par (s, v)) = v`.

Every point of `G` has radius at least `r`, and every point of `G` of radius below `2r` lies
in the image of `par`. This is exactly what a local implicit-function graph over a
kernel ball gives, outside a radius-`r` excision.

Put `F = [par ({r} × S(K))]` (the radius-`r` frontier) and `U = (Y / Circle) ∖ F`. Then
`e (t, [v]) = [par (r (1 + t), v)]` is a proper cone end in `U`:
- `e` is an open embedding;
- `e ((0, 3/4] × ·)` is closed in `U`;
- the complement of `e ((0, 1/2) × ·)` in `U` is compact;
- its quarter slice is the equivariant lift `v ↦ par (5r/4, v)`.
-/
noncomputable section
set_option autoImplicit false
namespace IndexTheory.Index.RadialGraphCollar
open Set Topology OrbitPrincipalFiber
open IndexTheory.Donaldson
open ComplexProjectiveLink (UnitSphere CircleQuotient)
open IndexTheory.Index.CircleQuotientCollar IndexTheory.Index.ConeEndBoundary

/-- The quarter radius of the end. -/
def collarQuarter : Ioo (0 : ℝ) 1 := ⟨1 / 4, by norm_num, by norm_num⟩

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [MulAction Circle Y]
  [ContinuousSMul Circle Y]
  {K : Type} [NormedAddCommGroup K] [NormedSpace ℂ K] [FiniteDimensional ℂ K]

/-- A radial graph structure at radius `r`. -/
structure RadialGraph (Y : Type) [TopologicalSpace Y] [MulAction Circle Y]
    (K : Type) [NormedAddCommGroup K] [NormedSpace ℂ K] (r : ℝ) where
  par : C(Ico r (2 * r) × UnitSphere K, Y)
  par_smul : ∀ s (z : Circle) v, par (s, z • v) = z • par (s, v)
  G : Set Y
  isOpen_G : IsOpen G
  rad : Y → ℝ
  continuousOn_rad : ContinuousOn rad G
  ang : Y → UnitSphere K
  continuousOn_ang : ContinuousOn ang (G ∩ {y | r < rad y})
  par_mem : ∀ q, par q ∈ G
  rad_par : ∀ q, rad (par q) = q.1
  ang_par : ∀ q, ang (par q) = q.2
  le_rad : ∀ y ∈ G, r ≤ rad y
  par_rad_ang : ∀ y (hy : y ∈ G) (h2 : rad y < 2 * r), par (⟨rad y, le_rad y hy, h2⟩, ang y) = y

variable {r : ℝ} (hr : 0 < r) (S : RadialGraph Y K r)

omit [T2Space Y] [CompactSpace Y] [ContinuousSMul Circle Y] [FiniteDimensional ℂ K] in
theorem radius_mem {r : ℝ} (hr : 0 < r) (t : Ioo (0 : ℝ) 1) : r * (1 + (t : ℝ)) ∈ Ico r (2 * r) :=
  ⟨by nlinarith [t.2.1], by nlinarith [t.2.2]⟩

/-- The cylinder parametrization `(t, v) ↦ par (r (1 + t), v)`. -/
def cyl : C(Ioo (0 : ℝ) 1 × UnitSphere K, Y) :=
  S.par.comp ⟨fun q => (⟨r * (1 + (q.1 : ℝ)), radius_mem hr q.1⟩, q.2),
    ((continuous_const.mul (continuous_const.add (continuous_subtype_val.comp continuous_fst))).subtype_mk
      _).prodMk continuous_snd⟩

omit [T2Space Y] [CompactSpace Y] [ContinuousSMul Circle Y] [FiniteDimensional ℂ K] in
theorem cyl_smul : ∀ t (z : Circle) v, cyl hr S (t, z • v) = z • cyl hr S (t, v) :=
  fun _ z v => S.par_smul _ z v

omit [T2Space Y] [CompactSpace Y] [ContinuousSMul Circle Y] [FiniteDimensional ℂ K] in
theorem rad_cyl (q : Ioo (0 : ℝ) 1 × UnitSphere K) : S.rad (cyl hr S q) = r * (1 + (q.1 : ℝ)) :=
  S.rad_par _

omit [T2Space Y] [CompactSpace Y] [ContinuousSMul Circle Y] [FiniteDimensional ℂ K] in
theorem ang_cyl (q : Ioo (0 : ℝ) 1 × UnitSphere K) : S.ang (cyl hr S q) = q.2 :=
  S.ang_par _

/-- The open region of radius in `(r, 2r)` inside `G`. -/
def annulus : Set Y := S.G ∩ {y | r < S.rad y ∧ S.rad y < 2 * r}

omit [T2Space Y] [CompactSpace Y] [ContinuousSMul Circle Y] [FiniteDimensional ℂ K] in
theorem isOpen_annulus : IsOpen (annulus S) := by
  have h := ContinuousOn.isOpen_inter_preimage S.continuousOn_rad S.isOpen_G (isOpen_Ioo (a := r) (b := 2 * r))
  convert h using 1
  ext y
  simp only [annulus, mem_inter_iff, mem_preimage, mem_Ioo]
  rfl

/-- The cylinder is homeomorphic to the annulus. -/
def cylHomeomorph : Ioo (0 : ℝ) 1 × UnitSphere K ≃ₜ annulus S where
  toFun q := ⟨cyl hr S q, S.par_mem _, by
    rw [Set.mem_ofPred_eq, rad_cyl]
    exact ⟨by nlinarith [q.1.2.1], by nlinarith [q.1.2.2]⟩⟩
  invFun y := (⟨S.rad y / r - 1, sub_pos.2 ((one_lt_div hr).2 y.2.2.1), by
      have h2 := y.2.2.2
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hr]
      linarith⟩, S.ang y)
  left_inv q := by
    apply Prod.ext
    · apply Subtype.ext
      change S.rad (cyl hr S q) / r - 1 = q.1
      rw [rad_cyl]
      field_simp
      ring
    · exact ang_cyl hr S q
  right_inv y := by
    apply Subtype.ext
    have hrad : r * (1 + (S.rad y / r - 1)) = S.rad y := by field_simp; ring
    exact (congrArg (fun s => S.par (s, S.ang y)) (Subtype.ext hrad)).trans
      (S.par_rad_ang y.1 y.2.1 y.2.2.2)
  continuous_toFun := (cyl hr S).continuous.subtype_mk _
  continuous_invFun := by
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) ?_
    · have h1 : ContinuousOn S.rad (annulus S) := S.continuousOn_rad.mono inter_subset_left
      exact ((continuousOn_iff_continuous_domRestrict.1 h1).div_const r).sub continuous_const
    · have h2 : ContinuousOn S.ang (annulus S) :=
        S.continuousOn_ang.mono fun y hy => ⟨hy.1, hy.2.1⟩
      exact continuousOn_iff_continuous_domRestrict.1 h2

omit [T2Space Y] [CompactSpace Y] [ContinuousSMul Circle Y] [FiniteDimensional ℂ K] in
theorem isOpenEmbedding_cyl : IsOpenEmbedding (cyl hr S) := by
  have h : (cyl hr S : Ioo (0 : ℝ) 1 × UnitSphere K → Y) = Subtype.val ∘ cylHomeomorph hr S := rfl
  rw [h]
  exact (isOpen_annulus S).isOpenEmbedding_subtypeVal.comp (cylHomeomorph hr S).isOpenEmbedding

/-- A radius in `[r, 2r)`. -/
def radiusAt (s : ℝ) (h1 : r ≤ s) (h2 : s < 2 * r) : Ico r (2 * r) := ⟨s, h1, h2⟩

/-- The parametrization at a fixed radius. -/
def parAt (s : Ico r (2 * r)) : C(UnitSphere K, Y) :=
  S.par.comp ⟨fun v => (s, v), continuous_const.prodMk continuous_id⟩

omit [T2Space Y] [CompactSpace Y] [ContinuousSMul Circle Y] [FiniteDimensional ℂ K] in
theorem r_lt_two_r {r : ℝ} (hr : 0 < r) : r < 2 * r := by linarith

/-- The radius-`r` frontier in the orbit base. -/
def frontierSet : Set (QuotientBase (X := Y)) :=
  range (fun v : UnitSphere K => OrbitPrincipalFiber.projection
    (parAt S (radiusAt r le_rfl (r_lt_two_r hr)) v))

omit [T2Space Y] [CompactSpace Y] [ContinuousSMul Circle Y] in
theorem isCompact_frontierSet : IsCompact (frontierSet hr S) := by
  have : ProperSpace K := FiniteDimensional.proper ℂ K
  have : CompactSpace (UnitSphere K) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  exact isCompact_range (continuous_quot_mk.comp (parAt S _).continuous)

omit [T2Space Y] [CompactSpace Y] [ContinuousSMul Circle Y] [FiniteDimensional ℂ K] in
/-- Points of the cylinder image are not on the frontier. -/
theorem collarOf_not_mem (q : Ioo (0 : ℝ) 1 × CircleQuotient K) :
    collarOf (cyl hr S) (cyl_smul hr S) q ∉ frontierSet hr S := by
  obtain ⟨t, q⟩ := q
  induction q using Quotient.inductionOn with
  | h v =>
  rintro ⟨w, hw⟩
  obtain ⟨z, hz⟩ := Quotient.exact hw
  have hzz : cyl hr S (t, z • v) = S.par (radiusAt r le_rfl (r_lt_two_r hr), w) := by
    rw [cyl_smul]; exact hz
  have hrad := congrArg S.rad hzz
  rw [rad_cyl, S.rad_par] at hrad
  have ht := t.2.1
  change r * (1 + (t : ℝ)) = r at hrad
  nlinarith

/-- The interior `U`: the orbit base minus the radius-`r` frontier. -/
def interiorSet : Set (QuotientBase (X := Y)) := (frontierSet hr S)ᶜ

/-- The collar, as a map into the interior. -/
def collar : C(Ioo (0 : ℝ) 1 × CircleQuotient K, interiorSet hr S) :=
  ⟨Set.codRestrict (collarOf (cyl hr S) (cyl_smul hr S)) _ (collarOf_not_mem hr S),
    (continuous_collarOf _ _).codRestrict _⟩

/-- The quarter-slice lift `v ↦ par (5r/4, v)`. -/
def quarterLift : C(UnitSphere K, Y) := parAt S ⟨r * (1 + (collarQuarter : ℝ)), radius_mem hr collarQuarter⟩

omit [T2Space Y] [CompactSpace Y] [FiniteDimensional ℂ K] in
theorem isOpenEmbedding_collar : IsOpenEmbedding (collar hr S) := by
  refine .of_continuous_injective_isOpenMap (collar hr S).continuous ?_ ?_
  · intro a b hab
    exact injective_collarOf (cyl hr S) (cyl_smul hr S) (isOpenEmbedding_cyl hr S).injective
      (congrArg Subtype.val hab)
  · exact (isOpenMap_collarOf (cyl hr S) (cyl_smul hr S) (isOpenEmbedding_cyl hr S).isOpenMap).codRestrict _

omit [T2Space Y] [CompactSpace Y] [ContinuousSMul Circle Y] [FiniteDimensional ℂ K] in
theorem collar_apply (t : Ioo (0 : ℝ) 1) (v : UnitSphere K) :
    (collar hr S (t, Quotient.mk _ v) : QuotientBase (X := Y)) =
      OrbitPrincipalFiber.projection (S.par (⟨r * (1 + (t : ℝ)), radius_mem hr t⟩, v)) := rfl

omit [T2Space Y] [CompactSpace Y] [ContinuousSMul Circle Y] [FiniteDimensional ℂ K] in
/-- A point of the base given by a parametrization point of radius strictly above `r`
and below `2r` lies on the collar. -/
theorem mem_collar_image (y : interiorSet hr S) (s : Ico r (2 * r)) (v : UnitSphere K)
    (hy : (y : QuotientBase (X := Y)) = OrbitPrincipalFiber.projection (S.par (s, v)))
    (hs : r < (s : ℝ)) :
    ∃ t : Ioo (0 : ℝ) 1, (t : ℝ) = s / r - 1 ∧ collar hr S (t, Quotient.mk _ v) = y := by
  have h1 : 0 < (s : ℝ) / r - 1 := sub_pos.2 ((one_lt_div hr).2 hs)
  have h2 : (s : ℝ) / r - 1 < 1 := by
    have := s.2.2
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hr]
    linarith
  refine ⟨⟨(s : ℝ) / r - 1, h1, h2⟩, rfl, ?_⟩
  apply Subtype.ext
  rw [collar_apply, hy]
  have hrad : r * (1 + ((s : ℝ) / r - 1)) = s := by field_simp; ring
  exact congrArg (fun s' => OrbitPrincipalFiber.projection (S.par (s', v))) (Subtype.ext hrad)

omit [T2Space Y] [CompactSpace Y] [ContinuousSMul Circle Y] [FiniteDimensional ℂ K] in
/-- A parametrization point at radius exactly `r` lies on the frontier. -/
theorem mem_frontier_of_radius (s : Ico r (2 * r)) (v : UnitSphere K) (hs : (s : ℝ) = r) :
    OrbitPrincipalFiber.projection (S.par (s, v)) ∈ frontierSet hr S :=
  ⟨v, by
    change OrbitPrincipalFiber.projection (S.par (radiusAt r le_rfl (r_lt_two_r hr), v)) = _
    rw [show radiusAt r le_rfl (r_lt_two_r hr) = s from Subtype.ext hs.symm]⟩

omit [T2Space Y] [CompactSpace Y] [ContinuousSMul Circle Y] in
theorem isClosed_collar_image [T2Space (QuotientBase (X := Y))] :
    IsClosed (collar hr S '' {q | (q.1 : ℝ) ≤ 3 / 4}) := by
  have : ProperSpace K := FiniteDimensional.proper ℂ K
  have : CompactSpace (UnitSphere K) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  let shell : Set (Ico r (2 * r) × UnitSphere K) := {q | (q.1 : ℝ) ≤ 7 / 4 * r}
  have hshell : IsCompact shell := by
    have hI : IsCompact {s : Ico r (2 * r) | (s : ℝ) ≤ 7 / 4 * r} := by
      rw [Subtype.isCompact_iff]
      convert (isCompact_Icc (a := r) (b := 7 / 4 * r)) using 1
      ext x
      simp only [mem_image, mem_ofPred_eq, Subtype.exists, mem_Ico, mem_Icc]
      constructor
      · rintro ⟨x, ⟨h1, -⟩, h3, rfl⟩
        exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩
        exact ⟨x, ⟨h1, by linarith⟩, h3, rfl⟩
    have := hI.prod (isCompact_univ (X := UnitSphere K))
    convert this using 1
    ext q
    simp [shell]
  let C₁ := OrbitPrincipalFiber.projection '' (S.par '' shell)
  have hC₁ : IsCompact C₁ := (hshell.image S.par.continuous).image continuous_quot_mk
  have heq : collar hr S '' {q | (q.1 : ℝ) ≤ 3 / 4} = Subtype.val ⁻¹' C₁ := by
    ext y
    constructor
    · rintro ⟨⟨t, q⟩, ht, rfl⟩
      induction q using Quotient.inductionOn with
      | h v =>
      refine ⟨S.par (⟨r * (1 + (t : ℝ)), radius_mem hr t⟩, v), ⟨_, ?_, rfl⟩, rfl⟩
      change r * (1 + (t : ℝ)) ≤ 7 / 4 * r
      have : (t : ℝ) ≤ 3 / 4 := ht
      nlinarith
    · rintro ⟨_, ⟨⟨s, v⟩, hs, rfl⟩, hy⟩
      have hs' : (s : ℝ) ≤ 7 / 4 * r := hs
      rcases eq_or_lt_of_le s.2.1 with h | h
      · exact absurd (hy ▸ mem_frontier_of_radius hr S s v h.symm) y.2
      · obtain ⟨t, ht, hte⟩ := mem_collar_image hr S y s v hy.symm h
        refine ⟨(t, Quotient.mk _ v), ?_, hte⟩
        change (t : ℝ) ≤ 3 / 4
        rw [ht, sub_le_iff_le_add, div_le_iff₀ hr]
        linarith
  rw [heq]
  exact hC₁.isClosed.preimage continuous_subtype_val

omit [T2Space Y] [CompactSpace Y] [ContinuousSMul Circle Y] [FiniteDimensional ℂ K] in
theorem isCompact_collar_complement [CompactSpace (QuotientBase (X := Y))]
    [ContinuousConstSMul Circle Y] :
    IsCompact (endSet (collar hr S) (1 / 2))ᶜ := by
  let S₁ : Set Y := S.G ∩ {y | S.rad y < 3 / 2 * r}
  have hS₁ : IsOpen S₁ := by
    have h := ContinuousOn.isOpen_inter_preimage S.continuousOn_rad S.isOpen_G
      (isOpen_Iio (a := 3 / 2 * r))
    convert h using 1
    ext y
    simp only [S₁, mem_inter_iff, mem_preimage, mem_Iio]
    rfl
  let O₁ := OrbitPrincipalFiber.projection '' S₁
  have hO₁ : IsOpen O₁ := MulAction.isOpenQuotientMap_quotientMk.isOpenMap _ hS₁
  have hfront : frontierSet hr S ⊆ O₁ := by
    rintro _ ⟨v, rfl⟩
    refine ⟨_, ⟨S.par_mem _, ?_⟩, rfl⟩
    change S.rad (S.par _) < 3 / 2 * r
    rw [S.rad_par]
    change r < 3 / 2 * r
    linarith
  have heq : (endSet (collar hr S) (1 / 2))ᶜ = Subtype.val ⁻¹' O₁ᶜ := by
    ext y
    simp only [mem_compl_iff, mem_preimage]
    apply not_congr
    constructor
    · rintro ⟨⟨t, q⟩, ht, rfl⟩
      induction q using Quotient.inductionOn with
      | h v =>
      refine ⟨S.par (⟨r * (1 + (t : ℝ)), radius_mem hr t⟩, v), ⟨S.par_mem _, ?_⟩, rfl⟩
      change S.rad (S.par _) < 3 / 2 * r
      rw [S.rad_par]
      change r * (1 + (t : ℝ)) < 3 / 2 * r
      have : (t : ℝ) < 1 / 2 := ht
      nlinarith
    · rintro ⟨y', ⟨hG, hrad0⟩, hy⟩
      have hrad : S.rad y' < 3 / 2 * r := hrad0
      have hle := S.le_rad y' hG
      have h2 : S.rad y' < 2 * r := by linarith
      have hpar := S.par_rad_ang y' hG h2
      have hy' : (y : QuotientBase (X := Y)) =
          OrbitPrincipalFiber.projection (S.par (⟨S.rad y', hle, h2⟩, S.ang y')) := by
        rw [hpar]; exact hy.symm
      rcases eq_or_lt_of_le hle with h | h
      · exact absurd (hy' ▸ mem_frontier_of_radius hr S ⟨S.rad y', hle, h2⟩ (S.ang y') h.symm) y.2
      · obtain ⟨t, ht, hte⟩ := mem_collar_image hr S y ⟨S.rad y', hle, h2⟩ (S.ang y') hy' h
        refine ⟨(t, Quotient.mk _ (S.ang y')), ?_, hte⟩
        change (t : ℝ) < 1 / 2
        rw [ht, sub_lt_iff_lt_add, div_lt_iff₀ hr]
        change S.rad y' < (1 / 2 + 1) * r
        linarith
  rw [heq, Subtype.isCompact_iff, image_preimage_eq_inter_range, Subtype.range_coe]
  have hsub : O₁ᶜ ⊆ interiorSet hr S := fun x hx hxF => hx (hfront hxF)
  rw [inter_eq_left.2 hsub]
  exact hO₁.isClosed_compl.isCompact

omit [T2Space Y] [CompactSpace Y] [ContinuousSMul Circle Y] [FiniteDimensional ℂ K] in
theorem quarterLift_smul : ∀ (z : Circle) v, quarterLift hr S (z • v) = z • quarterLift hr S v :=
  fun z v => S.par_smul _ z v

omit [T2Space Y] [CompactSpace Y] [ContinuousSMul Circle Y] [FiniteDimensional ℂ K] in
theorem collar_quarter (v : UnitSphere K) :
    (collar hr S (collarQuarter, Quotient.mk _ v) : QuotientBase (X := Y)) =
      OrbitPrincipalFiber.projection (quarterLift hr S v) := rfl

omit [T2Space Y] [CompactSpace Y] in
/-- **A proper collar from a radial graph structure.** -/
theorem exists_proper_collar [CompactSpace (QuotientBase (X := Y))] [T2Space (QuotientBase (X := Y))] :
    ∃ (U : Set (QuotientBase (X := Y))) (e : C(Ioo (0 : ℝ) 1 × CircleQuotient K, U))
      (h : C(UnitSphere K, Y)),
      U = (frontierSet hr S)ᶜ ∧ IsOpen U ∧ IsOpenEmbedding e ∧
      IsClosed (e '' {q | (q.1 : ℝ) ≤ 3 / 4}) ∧ IsCompact (endSet e (1 / 2))ᶜ ∧
      (∀ (z : Circle) v, h (z • v) = z • h v) ∧
      ∀ v, (e (collarQuarter, Quotient.mk _ v) : QuotientBase (X := Y)) =
        OrbitPrincipalFiber.projection (h v) :=
  ⟨interiorSet hr S, collar hr S, quarterLift hr S, rfl,
    (isCompact_frontierSet hr S).isClosed.isOpen_compl, isOpenEmbedding_collar hr S,
    isClosed_collar_image hr S, isCompact_collar_complement hr S, quarterLift_smul hr S,
    collar_quarter hr S⟩

end IndexTheory.Index.RadialGraphCollar
#lint- only unusedArguments simpNF checkType synTaut
