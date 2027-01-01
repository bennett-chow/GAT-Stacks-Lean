import IndexTheory.DeRham.DeRhamMayerVietorisStep
import IndexTheory.DeRham.SmoothRelativeHomology

/-!
# Mapping cones of cochain maps and relative cohomology

For a map `r : K → L` of nonnegatively graded real cochain complexes, the mapping cone with
`d(x, y) = (dx, r x - dy)` sits in a short exact sequence `0 → L[-1] → cone r → K → 0`, functorial
in commutative squares. A five lemma for the middle term shows that a square inducing cohomology
isomorphisms on both ends induces one on the cones, and when `r` is degreewise surjective its
kernel complex has the same cohomology as the cone.
-/
noncomputable section

open CategoryTheory

namespace IndexTheory.DeRham

section Cone

variable {K L : CochainComplex (ModuleCat.{0} ℝ) ℕ}

/-- The lower part `L^{n-1}` of the relative (mapping-cone) complex (zero in degree `0`). -/
def coneLowX (L : CochainComplex (ModuleCat.{0} ℝ) ℕ) : ℕ → ModuleCat.{0} ℝ
  | 0 => ModuleCat.of ℝ PUnit
  | n + 1 => L.X n

/-- `L^n` read as the lower part `coneLowX L (n + 1)`. -/
def toLow (L : CochainComplex (ModuleCat.{0} ℝ) ℕ) (n : ℕ) : L.X n →ₗ[ℝ] coneLowX L (n + 1) :=
  LinearMap.id

/-- The map `L^{n-1} → L^n` (`0` from degree `0`, the differential otherwise). -/
def coneLowD (L : CochainComplex (ModuleCat.{0} ℝ) ℕ) :
    (n : ℕ) → coneLowX L n →ₗ[ℝ] coneLowX L (n + 1)
  | 0 => 0
  | n + 1 => (L.d n (n + 1)).hom

theorem coneLowD_succ (L : CochainComplex (ModuleCat.{0} ℝ) ℕ) (n : ℕ) :
    coneLowD L (n + 1) = (toLow L (n + 1)).comp ((L.d n (n + 1)).hom) := rfl

theorem coneLowD_comp (L : CochainComplex (ModuleCat.{0} ℝ) ℕ) (n : ℕ) :
    (coneLowD L (n + 1)).comp (coneLowD L n) = 0 := by
  cases n with
  | zero => exact LinearMap.comp_zero _
  | succ n =>
    apply LinearMap.ext
    intro y
    exact congrArg (fun φ : L.X n ⟶ L.X (n + 1 + 1) => φ.hom y)
      (L.d_comp_d n (n + 1) (n + 1 + 1))

theorem coneLowD_toLow (L : CochainComplex (ModuleCat.{0} ℝ) ℕ) (n : ℕ) (x : L.X n) :
    coneLowD L (n + 1) (toLow L n x) = toLow L (n + 1) ((L.d n (n + 1)).hom x) := rfl

/-- The shifted complex `L[-1]`: `L^{n-1}` in degree `n`, with differential `-d`. -/
def coneLow (L : CochainComplex (ModuleCat.{0} ℝ) ℕ) : CochainComplex (ModuleCat.{0} ℝ) ℕ :=
  CochainComplex.of (coneLowX L) (fun n => ModuleCat.ofHom (-coneLowD L n)) (fun n => by
    apply ModuleCat.hom_ext
    change (-(coneLowD L (n + 1))).comp (-(coneLowD L n)) = 0
    rw [LinearMap.neg_comp, LinearMap.comp_neg, neg_neg]
    exact coneLowD_comp L n)

theorem coneLow_d (L : CochainComplex (ModuleCat.{0} ℝ) ℕ) (n : ℕ) :
    (coneLow L).d n (n + 1) = ModuleCat.ofHom (-coneLowD L n) := by
  simp only [coneLow, CochainComplex.of, CochainComplex.of.d, dite_true, eqToHom_refl]
  exact Category.comp_id _

/-- The degree-`n` term `K^n × L^{n-1}` of the relative complex. -/
abbrev relConeX (K L : CochainComplex (ModuleCat.{0} ℝ) ℕ) (n : ℕ) : ModuleCat.{0} ℝ :=
  ModuleCat.of ℝ (K.X n × coneLowX L n)

variable (r : K ⟶ L)

/-- The differential `(x, y) ↦ (dx, r x - dy)` of the relative complex. -/
def relConeD (n : ℕ) : relConeX K L n →ₗ[ℝ] relConeX K L (n + 1) :=
  LinearMap.prod ((K.d n (n + 1)).hom ∘ₗ LinearMap.fst ℝ _ _)
    ((toLow L n) ∘ₗ (r.f n).hom ∘ₗ LinearMap.fst ℝ _ _ - coneLowD L n ∘ₗ LinearMap.snd ℝ _ _)

@[simp]
theorem relConeD_apply (n : ℕ) (p : relConeX K L n) :
    relConeD r n p =
      ((K.d n (n + 1)).hom p.1, toLow L n ((r.f n).hom p.1) - coneLowD L n p.2) := rfl

theorem relConeD_relConeD (n : ℕ) (p : relConeX K L n) :
    relConeD r (n + 1) (relConeD r n p) = 0 := by
  rw [relConeD_apply, relConeD_apply]
  ext
  · exact congrArg (fun φ : K.X n ⟶ K.X (n + 1 + 1) => φ.hom p.1)
      (K.d_comp_d n (n + 1) (n + 1 + 1))
  · change toLow L (n + 1) ((r.f (n + 1)).hom ((K.d n (n + 1)).hom p.1)) -
      coneLowD L (n + 1) (toLow L n ((r.f n).hom p.1) - coneLowD L n p.2) = 0
    rw [map_sub, coneLowD_toLow, ← LinearMap.comp_apply (coneLowD L (n + 1)), coneLowD_comp,
      LinearMap.zero_apply, sub_zero]
    have h := congrArg (fun φ => φ.hom p.1) (r.comm n (n + 1))
    change (L.d n (n + 1)).hom ((r.f n).hom p.1) = (r.f (n + 1)).hom ((K.d n (n + 1)).hom p.1)
      at h
    rw [h, sub_self]

/-- **The relative (mapping-cone) complex** of a map of cochain complexes `r : K → L`:
`K^n × L^{n-1}` with differential `(x, y) ↦ (dx, r x - dy)`. For `r` the restriction from a
space to a subspace its cohomology is the relative cohomology. -/
def relCone : CochainComplex (ModuleCat.{0} ℝ) ℕ :=
  CochainComplex.of (relConeX K L) (fun n => ModuleCat.ofHom (relConeD r n)) (fun n => by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro p
    exact relConeD_relConeD r n p)

theorem relCone_d (n : ℕ) : (relCone r).d n (n + 1) = ModuleCat.ofHom (relConeD r n) := by
  simp only [relCone, CochainComplex.of_d]

/-- The inclusion `L[-1] → relCone r`, `y ↦ (0, y)`. -/
def relConeInl : coneLow L ⟶ relCone r where
  f n := ModuleCat.ofHom (LinearMap.inr ℝ (K.X n) (coneLowX L n))
  comm' i j hij := by
    have hj : i + 1 = j := by simpa using hij
    subst hj
    rw [coneLow_d, relCone_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro y
    change relConeD r i (0, y) = ((0 : K.X (i + 1)), -(coneLowD L i y))
    rw [relConeD_apply, map_zero, map_zero, map_zero, zero_sub]

/-- The projection `relCone r → K`, `(x, y) ↦ x`. -/
def relConeFst : relCone r ⟶ K where
  f n := ModuleCat.ofHom (LinearMap.fst ℝ (K.X n) (coneLowX L n))
  comm' i j hij := by
    have hj : i + 1 = j := by simpa using hij
    subst hj
    rw [relCone_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro p
    rfl

/-- The short exact sequence `0 → L[-1] → relCone r → K → 0`. -/
def relConeShortComplex : ShortComplex (CochainComplex (ModuleCat.{0} ℝ) ℕ) :=
  ShortComplex.mk (relConeInl r) (relConeFst r) (by
    ext n y
    rfl)

theorem relConeShortComplex_shortExact : (relConeShortComplex r).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · rw [ShortComplex.moduleCat_exact_iff]
    intro p hp
    refine ⟨p.2, ?_⟩
    have hp' : p.1 = 0 := hp
    exact Prod.ext hp'.symm rfl
  · exact (ModuleCat.mono_iff_injective _).mpr (fun a b h => congrArg Prod.snd h)
  · exact (ModuleCat.epi_iff_surjective _).mpr (fun x => ⟨(x, 0), rfl⟩)

end Cone

section ConeMaps

variable {K L K' L' : CochainComplex (ModuleCat.{0} ℝ) ℕ}

/-- A map `L → L'` on the lower parts. -/
def coneLowMapX (b : L ⟶ L') : (n : ℕ) → coneLowX L n →ₗ[ℝ] coneLowX L' n
  | 0 => 0
  | n + 1 => (b.f n).hom

theorem coneLowMapX_toLow (b : L ⟶ L') (n : ℕ) (x : L.X n) :
    coneLowMapX b (n + 1) (toLow L n x) = toLow L' n ((b.f n).hom x) := rfl

theorem coneLowD_coneLowMapX (b : L ⟶ L') (n : ℕ) (y : coneLowX L n) :
    coneLowD L' n (coneLowMapX b n y) = coneLowMapX b (n + 1) (coneLowD L n y) := by
  cases n with
  | zero =>
    change (0 : coneLowX L' 0 →ₗ[ℝ] coneLowX L' 1) (coneLowMapX b 0 y) =
      coneLowMapX b 1 ((0 : coneLowX L 0 →ₗ[ℝ] coneLowX L 1) y)
    rw [LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
  | succ n =>
    show (L'.d n (n + 1)).hom ((b.f n).hom y) = (b.f (n + 1)).hom ((L.d n (n + 1)).hom y)
    exact congrArg (fun φ => φ.hom y) (b.comm n (n + 1))

/-- The induced map `L[-1] → L'[-1]`. -/
def coneLowMap (b : L ⟶ L') : coneLow L ⟶ coneLow L' where
  f n := ModuleCat.ofHom (coneLowMapX b n)
  comm' i j hij := by
    have hj : i + 1 = j := by simpa using hij
    subst hj
    rw [coneLow_d, coneLow_d]
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun (y : coneLowX L i) => ?_
    show -(coneLowD L' i (coneLowMapX b i y)) = coneLowMapX b (i + 1) (-(coneLowD L i y))
    rw [coneLowD_coneLowMapX, map_neg]

variable {r : K ⟶ L} {r' : K' ⟶ L'}

/-- The map of relative complexes induced by a commutative square. -/
def relConeMap (a : K ⟶ K') (b : L ⟶ L') (h : a ≫ r' = r ≫ b) : relCone r ⟶ relCone r' where
  f n := ModuleCat.ofHom (LinearMap.prodMap (a.f n).hom (coneLowMapX b n))
  comm' i j hij := by
    have hj : i + 1 = j := by simpa using hij
    subst hj
    rw [relCone_d, relCone_d]
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun (p : relConeX K L i) => ?_
    have h1 := congrArg (fun φ => φ.hom p.1) (a.comm i (i + 1))
    have h2 := congrArg (fun φ : K ⟶ L' => (φ.f i).hom p.1) h
    change (K'.d i (i + 1)).hom ((a.f i).hom p.1) =
      (a.f (i + 1)).hom ((K.d i (i + 1)).hom p.1) at h1
    change (r'.f i).hom ((a.f i).hom p.1) = (b.f i).hom ((r.f i).hom p.1) at h2
    refine Prod.ext ?_ ?_
    · change (K'.d i (i + 1)).hom ((a.f i).hom p.1) = (a.f (i + 1)).hom ((K.d i (i + 1)).hom p.1)
      exact h1
    · change toLow L' i ((r'.f i).hom ((a.f i).hom p.1)) - coneLowD L' i (coneLowMapX b i p.2) =
        coneLowMapX b (i + 1) (toLow L i ((r.f i).hom p.1) - coneLowD L i p.2)
      rw [map_sub, coneLowMapX_toLow, coneLowD_coneLowMapX, h2]

/-- The induced morphism of the short exact sequences `0 → L[-1] → relCone → K → 0`. -/
def relConeShortComplexMap (a : K ⟶ K') (b : L ⟶ L') (h : a ≫ r' = r ≫ b) :
    relConeShortComplex r ⟶ relConeShortComplex r' where
  τ₁ := coneLowMap b
  τ₂ := relConeMap a b h
  τ₃ := a
  comm₁₂ := by
    ext n y
    change ((0 : K'.X n), coneLowMapX b n y) = ((a.f n).hom 0, coneLowMapX b n y)
    rw [map_zero]
  comm₂₃ := by
    ext n p
    rfl

end ConeMaps

section ConeHomology

variable {L L' : CochainComplex (ModuleCat.{0} ℝ) ℕ}

theorem map_mem_cocomplexCycles {K K' : CochainComplex (ModuleCat.{0} ℝ) ℕ}
    (φ : K ⟶ K') (k : ℕ) (z : cocomplexCycles K k) :
    (φ.f k).hom z ∈ cocomplexCycles K' k := by
  have h := congrArg (fun ψ => ψ.hom (z : K.X k)) (φ.comm k (k + 1))
  change (K'.d k (k + 1)).hom ((φ.f k).hom z) = (φ.f (k + 1)).hom ((K.d k (k + 1)).hom z) at h
  change (K'.d k (k + 1)).hom ((φ.f k).hom z) = 0
  rw [h]
  have hz : (K.d k (k + 1)).hom (z : K.X k) = 0 := z.2
  rw [hz, map_zero]

theorem homologyMap_cocomplexCycleClass {K K' : CochainComplex (ModuleCat.{0} ℝ) ℕ}
    (φ : K ⟶ K') (k : ℕ) (z : cocomplexCycles K k) :
    (HomologicalComplex.homologyMap φ k).hom (cocomplexCycleClass K k z) =
      cocomplexCycleClass K' k ⟨(φ.f k).hom z, map_mem_cocomplexCycles φ k z⟩ := by
  apply (ModuleCat.mono_iff_injective (K'.homologyι k)).mp inferInstance
  rw [cocomplexCycleClass_homologyι]
  have h1 := congrArg (fun g => g.hom (cocomplexCycleClass K k z))
    (HomologicalComplex.homologyι_naturality φ k)
  have h2 := congrArg (fun g => g.hom (z : K.X k)) (HomologicalComplex.p_opcyclesMap φ k)
  change (K'.homologyι k) ((HomologicalComplex.homologyMap φ k).hom _) =
    (HomologicalComplex.opcyclesMap φ k).hom ((K.homologyι k) _) at h1
  rw [h1, cocomplexCycleClass_homologyι]
  exact h2

theorem mem_cocomplexCycles_coneLow_succ (n : ℕ) (y : L.X n) :
    (toLow L n y : coneLowX L (n + 1)) ∈ cocomplexCycles (coneLow L) (n + 1) ↔
      y ∈ cocomplexCycles L n := by
  change ((coneLow L).d (n + 1) (n + 1 + 1)).hom (toLow L n y) = 0 ↔ (L.d n (n + 1)).hom y = 0
  rw [coneLow_d]
  change -(coneLowD L (n + 1) (toLow L n y)) = 0 ↔ _
  rw [neg_eq_zero]
  rfl

theorem coneLow_class_eq_zero_iff (n : ℕ) (y : L.X n)
    (hy : (toLow L n y : coneLowX L (n + 1)) ∈ cocomplexCycles (coneLow L) (n + 1)) :
    cocomplexCycleClass (coneLow L) (n + 1) ⟨_, hy⟩ = 0 ↔
      cocomplexCycleClass L n ⟨y, (mem_cocomplexCycles_coneLow_succ n y).mp hy⟩ = 0 := by
  rw [cocomplexCycleClass_eq_zero_iff_succ, coneLow_d]
  cases n with
  | zero =>
    rw [← map_zero (cocomplexCycleClass L 0), (cocomplexCycleClass_zero_injective L).eq_iff]
    constructor
    · rintro ⟨(z : coneLowX L 0), hz⟩
      apply Subtype.ext
      have hz' : -((0 : coneLowX L 0 →ₗ[ℝ] coneLowX L 1) z) = toLow L 0 y := hz
      rw [LinearMap.zero_apply, neg_zero] at hz'
      exact hz'.symm
    · intro h0
      refine ⟨0, ?_⟩
      have h0' : y = 0 := congrArg Subtype.val h0
      change -(coneLowD L 0 0) = toLow L 0 y
      rw [map_zero, neg_zero, h0']
      rfl
  | succ n =>
    rw [cocomplexCycleClass_eq_zero_iff_succ]
    constructor
    · rintro ⟨(z : L.X n), hz⟩
      refine ⟨-z, ?_⟩
      change -((L.d n (n + 1)).hom z) = y at hz
      rw [map_neg]
      exact hz
    · rintro ⟨z, hz⟩
      refine ⟨-(toLow L n z), ?_⟩
      change -(coneLowD L (n + 1) (-(toLow L n z))) = toLow L (n + 1) y
      rw [map_neg, neg_neg, coneLowD_toLow, hz]

/-- **Quasi-isomorphisms pass to the shifted complexes.** -/
theorem quasiIso_coneLowMap (b : L ⟶ L') (hb : ∀ n, Function.Bijective
    (HomologicalComplex.homologyMap b n).hom) (n : ℕ) :
    Function.Bijective (HomologicalComplex.homologyMap (coneLowMap b) n).hom := by
  cases n with
  | zero =>
    have hs : ∀ (C : CochainComplex (ModuleCat.{0} ℝ) ℕ),
        Subsingleton ((coneLow C).homology 0) := by
      intro C
      refine ⟨fun u v => ?_⟩
      obtain ⟨u', rfl⟩ := cocomplexCycleClass_surjective (coneLow C) 0 u
      obtain ⟨v', rfl⟩ := cocomplexCycleClass_surjective (coneLow C) 0 v
      congr 1
      apply Subtype.ext
      exact Subsingleton.elim (α := PUnit) _ _
    have := hs L
    have := hs L'
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun v => ⟨0, Subsingleton.elim _ _⟩⟩
  | succ n =>
    have hz : ∀ {C : CochainComplex (ModuleCat.{0} ℝ) ℕ} (w : coneLowX C (n + 1))
        (hw : w ∈ cocomplexCycles (coneLow C) (n + 1)),
        cocomplexCycleClass (coneLow C) (n + 1) ⟨w, hw⟩ = 0 ↔
          cocomplexCycleClass C n ⟨w, (mem_cocomplexCycles_coneLow_succ n w).mp hw⟩ = 0 :=
      fun w hw => coneLow_class_eq_zero_iff n w hw
    constructor
    · rw [injective_iff_map_eq_zero]
      intro c hc
      obtain ⟨⟨(y0 : coneLowX L (n + 1)), hy0⟩, rfl⟩ :=
        cocomplexCycleClass_surjective (coneLow L) (n + 1) c
      rw [homologyMap_cocomplexCycleClass] at hc
      have hc' := (hz _ _).mp hc
      refine (hz y0 hy0).mpr ?_
      have hb0 := homologyMap_cocomplexCycleClass b n
        ⟨y0, (mem_cocomplexCycles_coneLow_succ n y0).mp hy0⟩
      have hb1 : (HomologicalComplex.homologyMap b n).hom (cocomplexCycleClass L n
          ⟨y0, (mem_cocomplexCycles_coneLow_succ n y0).mp hy0⟩) = 0 := by
        rw [hb0]
        exact hc'
      exact (injective_iff_map_eq_zero _).mp (hb n).1 _ hb1
    · intro c'
      obtain ⟨⟨(w : coneLowX L' (n + 1)), hw⟩, rfl⟩ :=
        cocomplexCycleClass_surjective (coneLow L') (n + 1) c'
      have hwL := (mem_cocomplexCycles_coneLow_succ n w).mp hw
      obtain ⟨c, hc⟩ := (hb n).2 (cocomplexCycleClass L' n ⟨w, hwL⟩)
      obtain ⟨⟨y0, hyL⟩, rfl⟩ := cocomplexCycleClass_surjective L n c
      have hy0 := (mem_cocomplexCycles_coneLow_succ n y0).mpr hyL
      refine ⟨cocomplexCycleClass (coneLow L) (n + 1) ⟨y0, hy0⟩, ?_⟩
      rw [homologyMap_cocomplexCycleClass b n] at hc
      rw [homologyMap_cocomplexCycleClass, ← sub_eq_zero, ← map_sub]
      have hd : (⟨coneLowMapX b (n + 1) y0, map_mem_cocomplexCycles (coneLowMap b) (n + 1)
          ⟨y0, hy0⟩⟩ : cocomplexCycles (coneLow L') (n + 1)) - ⟨w, hw⟩ =
          ⟨coneLowMapX b (n + 1) y0 - w, Submodule.sub_mem _
            (map_mem_cocomplexCycles (coneLowMap b) (n + 1) ⟨y0, hy0⟩) hw⟩ := rfl
      rw [← sub_eq_zero, ← map_sub] at hc
      have key : cocomplexCycleClass (coneLow L') (n + 1) ⟨coneLowMapX b (n + 1) y0 - w,
          Submodule.sub_mem _ (map_mem_cocomplexCycles (coneLowMap b) (n + 1) ⟨y0, hy0⟩) hw⟩ = 0 :=
        (hz _ _).mpr hc
      exact (congrArg (cocomplexCycleClass (coneLow L') (n + 1)) hd).trans key

end ConeHomology

section FiveLemmaMiddle

variable {C : Type*} [Category C] [Abelian C]

/-- For a morphism `φ` of short exact sequences of `ℕ`-indexed cochain complexes, if `φ.τ₁` and
`φ.τ₃` induce isomorphisms in cohomology in every degree, then so does `φ.τ₂`. -/
theorem isIso_homologyMap_τ₂_of_shortExact {S₁ S₂ : ShortComplex (CochainComplex C ℕ)}
    (φ : S₁ ⟶ S₂) (hS₁ : S₁.ShortExact) (hS₂ : S₂.ShortExact)
    (h₁ : ∀ n, IsIso (HomologicalComplex.homologyMap φ.τ₁ n))
    (h₃ : ∀ n, IsIso (HomologicalComplex.homologyMap φ.τ₃ n)) (n : ℕ) :
    IsIso (HomologicalComplex.homologyMap φ.τ₂ n) := by
  have hepi : Epi (HomologicalComplex.homologyMap φ.τ₂ n) := by
    have := h₁ n
    have := h₃ n
    have := h₁ (n + 1)
    exact Abelian.epi_of_epi_of_epi_of_mono'' (k := 0) (by omega)
      (HomologicalComplex.HomologySequence.composableArrows₅_exact hS₁ n (n + 1) rfl)
      (HomologicalComplex.HomologySequence.composableArrows₅_exact hS₂ n (n + 1) rfl)
      (HomologicalComplex.HomologySequence.mapComposableArrows₅ φ hS₁ hS₂ n (n + 1) rfl)
      0 1 2 3 rfl rfl rfl rfl
      (show Epi (HomologicalComplex.homologyMap φ.τ₁ n) from inferInstance)
      (show Epi (HomologicalComplex.homologyMap φ.τ₃ n) from inferInstance)
      (show Mono (HomologicalComplex.homologyMap φ.τ₁ (n + 1)) from inferInstance)
  have hmono : Mono (HomologicalComplex.homologyMap φ.τ₂ n) := by
    cases n with
    | zero =>
      have m₂ : Mono (HomologicalComplex.homologyMap S₂.f 0) := by
        have := hS₂.mono_f
        exact HomologicalComplex.mono_homologyMap_of_mono_of_not_rel _ 0 (fun i => by simp)
      have := h₁ 0
      have := h₃ 0
      exact Abelian.mono_of_mono_of_mono_of_mono
        (HomologicalComplex.HomologySequence.mapComposableArrows₂ φ 0)
        (HomologicalComplex.HomologySequence.composableArrows₂_exact hS₁ 0) m₂
        (show Mono (HomologicalComplex.homologyMap φ.τ₁ 0) from inferInstance)
        (show Mono (HomologicalComplex.homologyMap φ.τ₃ 0) from inferInstance)
    | succ n =>
      have := h₃ n
      have := h₁ (n + 1)
      have := h₃ (n + 1)
      exact Abelian.mono_of_epi_of_mono_of_mono'' (k := 2) (by omega)
        (HomologicalComplex.HomologySequence.composableArrows₅_exact hS₁ n (n + 1) rfl)
        (HomologicalComplex.HomologySequence.composableArrows₅_exact hS₂ n (n + 1) rfl)
        (HomologicalComplex.HomologySequence.mapComposableArrows₅ φ hS₁ hS₂ n (n + 1) rfl)
        2 3 4 5 rfl rfl rfl rfl
        (show Epi (HomologicalComplex.homologyMap φ.τ₃ n) from inferInstance)
        (show Mono (HomologicalComplex.homologyMap φ.τ₁ (n + 1)) from inferInstance)
        (show Mono (HomologicalComplex.homologyMap φ.τ₃ (n + 1)) from inferInstance)
  exact isIso_of_mono_of_epi _

end FiveLemmaMiddle

section ConeQuasiIso

variable {K L K' L' : CochainComplex (ModuleCat.{0} ℝ) ℕ} {r : K ⟶ L} {r' : K' ⟶ L'}

theorem isIso_homologyMap_of_bijective {X Y : CochainComplex (ModuleCat.{0} ℝ) ℕ} (f : X ⟶ Y)
    (n : ℕ) (h : Function.Bijective (HomologicalComplex.homologyMap f n).hom) :
    IsIso (HomologicalComplex.homologyMap f n) := by
  have : Mono (HomologicalComplex.homologyMap f n) := (ModuleCat.mono_iff_injective _).mpr h.1
  have : Epi (HomologicalComplex.homologyMap f n) := (ModuleCat.epi_iff_surjective _).mpr h.2
  exact isIso_of_mono_of_epi _

/-- **The relative complexes are quasi-isomorphic** when the two ends are: for a commutative square
`a, b` whose maps induce bijections in cohomology, the induced map of relative complexes does. -/
theorem relConeMap_bijective (a : K ⟶ K') (b : L ⟶ L') (h : a ≫ r' = r ≫ b)
    (ha : ∀ n, Function.Bijective (HomologicalComplex.homologyMap a n).hom)
    (hb : ∀ n, Function.Bijective (HomologicalComplex.homologyMap b n).hom) (n : ℕ) :
    Function.Bijective (HomologicalComplex.homologyMap (relConeMap a b h) n).hom := by
  have hi := isIso_homologyMap_τ₂_of_shortExact (relConeShortComplexMap a b h)
    (relConeShortComplex_shortExact r) (relConeShortComplex_shortExact r')
    (fun m => isIso_homologyMap_of_bijective _ m (quasiIso_coneLowMap b hb m))
    (fun m => isIso_homologyMap_of_bijective _ m (ha m)) n
  have hi' : IsIso (HomologicalComplex.homologyMap (relConeMap a b h) n) := hi
  exact ⟨(ModuleCat.mono_iff_injective _).mp inferInstance,
    (ModuleCat.epi_iff_surjective _).mp inferInstance⟩

end ConeQuasiIso

section KernelComparison

variable {R K L : CochainComplex (ModuleCat.{0} ℝ) ℕ} (ι : R ⟶ K) (r : K ⟶ L)

/-- The comparison `R → relCone r`, `u ↦ (ι u, 0)`, from a kernel complex of `r`. -/
def kerToRelCone (hcomp : ι ≫ r = 0) : R ⟶ relCone r where
  f n := ModuleCat.ofHom (LinearMap.prod (ι.f n).hom 0)
  comm' i j hij := by
    have hj : i + 1 = j := by simpa using hij
    subst hj
    rw [relCone_d]
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun (u : R.X i) => ?_
    have h1 := congrArg (fun φ => φ.hom u) (ι.comm i (i + 1))
    change (K.d i (i + 1)).hom ((ι.f i).hom u) = (ι.f (i + 1)).hom ((R.d i (i + 1)).hom u) at h1
    have h2 : (r.f i).hom ((ι.f i).hom u) = 0 := by
      have := congrArg (fun φ : R ⟶ L => (φ.f i).hom u) hcomp
      exact this
    refine Prod.ext ?_ ?_
    · exact h1
    · change toLow L i ((r.f i).hom ((ι.f i).hom u)) - coneLowD L i 0 = 0
      rw [h2, map_zero, map_zero, sub_zero]

theorem kerToRelCone_apply (hcomp : ι ≫ r = 0) (n : ℕ) (u : R.X n) :
    ((kerToRelCone ι r hcomp).f n).hom u = (((ι.f n).hom u, 0) : relConeX K L n) := rfl

variable {ι r}

/-- **A kernel complex computes the relative cohomology of a surjection.** If `ι : R → K` is
injective with image the kernel of the degreewise surjective `r : K → L`, then
`u ↦ (ι u, 0)` induces a bijection `H(R) → H(relCone r)`. -/
theorem kerToRelCone_bijective (hcomp : ι ≫ r = 0) (hι : ∀ n, Function.Injective (ι.f n).hom)
    (hr : ∀ n, Function.Surjective (r.f n).hom)
    (hex : ∀ n (x : K.X n), (r.f n).hom x = 0 → ∃ u, (ι.f n).hom u = x) (n : ℕ) :
    Function.Bijective (HomologicalComplex.homologyMap (kerToRelCone ι r hcomp) n).hom := by
  have hd : ∀ m (u : R.X m), (K.d m (m + 1)).hom ((ι.f m).hom u) =
      (ι.f (m + 1)).hom ((R.d m (m + 1)).hom u) := fun m u =>
    congrArg (fun φ => φ.hom u) (ι.comm m (m + 1))
  have hrd : ∀ m (x : K.X m), (L.d m (m + 1)).hom ((r.f m).hom x) =
      (r.f (m + 1)).hom ((K.d m (m + 1)).hom x) := fun m x =>
    congrArg (fun φ => φ.hom x) (r.comm m (m + 1))
  have hri : ∀ m (u : R.X m), (r.f m).hom ((ι.f m).hom u) = 0 := fun m u =>
    congrArg (fun φ : R ⟶ L => (φ.f m).hom u) hcomp
  constructor
  · rw [injective_iff_map_eq_zero]
    intro c hc
    obtain ⟨⟨u, hu⟩, rfl⟩ := cocomplexCycleClass_surjective R n c
    rw [homologyMap_cocomplexCycleClass] at hc
    cases n with
    | zero =>
      rw [← map_zero (cocomplexCycleClass (relCone r) 0),
        (cocomplexCycleClass_zero_injective _).eq_iff] at hc
      have h0 : (ι.f 0).hom u = 0 := congrArg (fun q : relConeX K L 0 => q.1)
        (congrArg Subtype.val hc)
      have hu0 : u = 0 := hι 0 (h0.trans (map_zero _).symm)
      rw [← map_zero (cocomplexCycleClass R 0)]
      congr 1
      exact Subtype.ext hu0
    | succ m =>
      rw [cocomplexCycleClass_eq_zero_iff_succ] at hc
      obtain ⟨⟨w, z⟩, hwz⟩ := hc
      rw [relCone_d] at hwz
      have hw1 : (K.d m (m + 1)).hom w = (ι.f (m + 1)).hom u :=
        congrArg (fun q : relConeX K L (m + 1) => q.1) hwz
      have hw2 : toLow L m ((r.f m).hom w) - coneLowD L m z = 0 :=
        congrArg (fun q : relConeX K L (m + 1) => q.2) hwz
      rw [sub_eq_zero] at hw2
      rw [cocomplexCycleClass_eq_zero_iff_succ]
      -- find v with ι v = w - d w'
      have hex' : ∃ v : R.X m, (K.d m (m + 1)).hom ((ι.f m).hom v) = (ι.f (m + 1)).hom u := by
        cases m with
        | zero =>
          have hrw : (r.f 0).hom w = 0 := by
            have : coneLowD L 0 z = 0 := rfl
            rw [this] at hw2
            exact hw2
          obtain ⟨v, hv⟩ := hex 0 w hrw
          exact ⟨v, by rw [hv, hw1]⟩
        | succ k =>
          obtain ⟨w', hw'⟩ := hr k z
          have hrw : (r.f (k + 1)).hom (w - (K.d k (k + 1)).hom w') = 0 := by
            rw [map_sub, ← hrd, hw']
            change (r.f (k + 1)).hom w - (L.d k (k + 1)).hom z = 0
            rw [sub_eq_zero]
            exact hw2
          obtain ⟨v, hv⟩ := hex (k + 1) _ hrw
          refine ⟨v, ?_⟩
          rw [hv, map_sub, hw1]
          have hdd : (K.d (k + 1) (k + 1 + 1)).hom ((K.d k (k + 1)).hom w') = 0 :=
            congrArg (fun φ => φ.hom w') (K.d_comp_d k (k + 1) (k + 1 + 1))
          rw [hdd, sub_zero]
      obtain ⟨v, hv⟩ := hex'
      refine ⟨v, hι (m + 1) ?_⟩
      rw [← hd]
      exact hv
  · intro c
    obtain ⟨⟨p, hp⟩, rfl⟩ := cocomplexCycleClass_surjective (relCone r) n c
    obtain ⟨x, y⟩ := p
    have hp' : relConeD r n (x, y) = 0 := by
      have := hp
      change ((relCone r).d n (n + 1)).hom (x, y) = 0 at this
      rw [relCone_d] at this
      exact this
    rw [relConeD_apply] at hp'
    have hx : (K.d n (n + 1)).hom x = 0 := congrArg Prod.fst hp'
    have hy : toLow L n ((r.f n).hom x) - coneLowD L n y = 0 := congrArg Prod.snd hp'
    cases n with
    | zero =>
      have hrx : (r.f 0).hom x = 0 := by
        have : coneLowD L 0 y = 0 := rfl
        rw [this, sub_zero] at hy
        exact hy
      obtain ⟨u, hu⟩ := hex 0 x hrx
      have hucyc : u ∈ cocomplexCycles R 0 := by
        change (R.d 0 1).hom u = 0
        apply hι 1
        rw [← hd, hu, hx, map_zero]
      refine ⟨cocomplexCycleClass R 0 ⟨u, hucyc⟩, ?_⟩
      rw [homologyMap_cocomplexCycleClass]
      congr 1
      apply Subtype.ext
      change (((ι.f 0).hom u, 0) : relConeX K L 0) = (x, y)
      rw [hu]
      exact Prod.ext rfl (Subsingleton.elim (α := PUnit) _ _)
    | succ m =>
      obtain ⟨w, hw⟩ := hr m y
      have hx' : (r.f (m + 1)).hom (x - (K.d m (m + 1)).hom w) = 0 := by
        rw [map_sub, ← hrd, hw, sub_eq_zero]
        rw [sub_eq_zero] at hy
        exact hy
      obtain ⟨u, hu⟩ := hex (m + 1) _ hx'
      have hucyc : u ∈ cocomplexCycles R (m + 1) := by
        change (R.d (m + 1) (m + 1 + 1)).hom u = 0
        apply hι (m + 1 + 1)
        rw [← hd, hu, map_sub, hx, zero_sub, map_zero, neg_eq_zero]
        exact congrArg (fun φ => φ.hom w) (K.d_comp_d m (m + 1) (m + 1 + 1))
      refine ⟨cocomplexCycleClass R (m + 1) ⟨u, hucyc⟩, ?_⟩
      rw [homologyMap_cocomplexCycleClass, ← sub_eq_zero, ← map_sub,
        cocomplexCycleClass_eq_zero_iff_succ]
      refine ⟨((-w, 0) : relConeX K L m), ?_⟩
      rw [relCone_d]
      change relConeD r m (-w, 0) = (((ι.f (m + 1)).hom u, 0) : relConeX K L (m + 1)) - (x, y)
      rw [relConeD_apply, map_zero, sub_zero, hu]
      refine Prod.ext ?_ ?_
      · change (K.d m (m + 1)).hom (-w) = x - (K.d m (m + 1)).hom w - x
        rw [map_neg]
        abel
      · change toLow L m ((r.f m).hom (-w)) = 0 - y
        rw [map_neg, hw, zero_sub]
        rfl

end KernelComparison

end IndexTheory.DeRham
