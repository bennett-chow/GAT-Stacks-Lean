import IndexTheory.Hodge.CollarGluingMinus

/-!
# The K-side APS solutions (`Ω⁻`) and the extended `L²` kernel

Step K4 of the link `ind_heat = apsIndexEnd`, completed for `Ω⁻`. Setting `IdElongation C g`: the
interior `U = int K` carries the original metric `g` and the elongated metric `ĝ` of the cylindrical
end `C` (same orientation); they agree off `e(Y × [ε/8, ∞))`, and `e = c ∘ (id × neckReparam ε)` for
the inner half of the isometric neck `c`.

* `IdElongation.kerAPSMinus`: `Ω⁻` solutions of `Df = 0` for `g` on `int K` with the APS condition at
  `∂K` (the neck coefficients of the modes with `λ < 0` tend to `0` as `t → 0⁻`).
* Unique continuation: along the end (`CylindricalEnd.eq_zero_of_apply_eq_zero_off`) and through the
  neck (`IdElongation.eq_zero_of_apply_eq_zero_off`).
* The reverse gluing `revF` (an extended solution `F` ↦ a K-side solution), built from the neck mode
  series `serK` and its end form `serU = (id × φ)^* serK`.
* **`IdElongation.kerAPSMinusEquiv`**: `kerAPSMinus ≃ₗ[ℝ] C.extKernelMinus` (the gluing map of
  `CollarGluingMinus`), and `finrank_kerAPSMinus`.
-/

noncomputable section

open Set Filter Bundle Manifold DifferentialGeometry MeasureTheory
open scoped Manifold ContDiff Topology

namespace IndexTheory

open Collar

section AltCancel

/-- Cancel an invertible linear map on the right of a continuous alternating map. -/
theorem altMap_cancel_right {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {A B : F [⋀^Fin k]→L[ℝ] ℝ} (T : E ≃L[ℝ] F)
    (hAB : A.compContinuousLinearMap (T : E →L[ℝ] F) = B.compContinuousLinearMap (T : E →L[ℝ] F)) :
    A = B := by
  ext v
  have := congrArg (fun X : E [⋀^Fin k]→L[ℝ] ℝ => X (fun i => T.symm (v i))) hAB
  simpa [Function.comp_def] using this

theorem orientation_map_refl_cle {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (x : Orientation ℝ E (Fin 4)) :
    Orientation.map (Fin 4) (ContinuousLinearEquiv.refl ℝ E).toLinearEquiv x = x := by
  rw [show (ContinuousLinearEquiv.refl ℝ E).toLinearEquiv = LinearEquiv.refl ℝ E from rfl,
    Orientation.map_refl]
  rfl

end AltCancel

section IdTransport

variable {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N]
  [BoundarylessManifold IN N]

omit [FiniteDimensional ℝ EN] [BoundarylessManifold IN N] in
theorem mapPullAt_id_of_eq {k : ℕ} {w α : DifferentialForm IN N k} {q : N} (h : w q = α q) :
    MapPullAt (id : N → N) (fun q => ContinuousLinearEquiv.refl ℝ (TangentSpace IN q)) w α q := by
  unfold MapPullAt
  rw [h]
  rfl

omit [FiniteDimensional ℝ EN] [BoundarylessManifold IN N] in
theorem MapPullAt.eq_of_id {k : ℕ} {w α : DifferentialForm IN N k} {q : N}
    (h : MapPullAt (id : N → N) (fun q => ContinuousLinearEquiv.refl ℝ (TangentSpace IN q)) w α q) :
    w q = α q :=
  h.trans rfl

/-- **Locality of the signature operator**: two tuples that agree on an open set `W`, for two
metrics that agree on `W` (same orientation), have the same `D` on `W`. -/
theorem dirac_apply_eq_of_eqOn {gN gM : SmoothRiemannianMetric IN N} {oN : ManifoldOrientation IN N 4}
    {W : Set N} (hW : IsOpen W) (hiso : ∀ q ∈ W, ∀ v w, gM.inner q v w = gN.inner q v w)
    {w α : DifferentialForm IN N 0 × DifferentialForm IN N 1 × DifferentialForm IN N 2 ×
      DifferentialForm IN N 3 × DifferentialForm IN N 4}
    (h1 : ∀ q ∈ W, w.1 q = α.1 q ∧ w.2.1 q = α.2.1 q ∧ w.2.2.1 q = α.2.2.1 q ∧
      w.2.2.2.1 q = α.2.2.2.1 q ∧ w.2.2.2.2 q = α.2.2.2.2 q) {p : N} (hp : p ∈ W) :
    let Dw := (signatureComplex4 gN oN).dirac w
    let Dα := (signatureComplex4 gM oN).dirac α
    Dw.1 p = Dα.1 p ∧ Dw.2.1 p = Dα.2.1 p ∧ Dw.2.2.1 p = Dα.2.2.1 p ∧
      Dw.2.2.2.1 p = Dα.2.2.2.1 p ∧ Dw.2.2.2.2 p = Dα.2.2.2.2 p := by
  intro Dw Dα
  have hm := mapPullAt_dirac (gN := gN) (oN := oN) (gM := gM) (oM := oN) (φ := (id : N → N))
    (L := fun q => ContinuousLinearEquiv.refl ℝ (TangentSpace IN q)) contMDiff_id
    (fun q v => by rw [mfderiv_id]; rfl) hW (fun q hq v w => hiso q hq v w)
    (fun q _ => orientation_map_refl_cle _) (w := w) (α := α)
    (fun q hq => ⟨mapPullAt_id_of_eq (h1 q hq).1, mapPullAt_id_of_eq (h1 q hq).2.1,
      mapPullAt_id_of_eq (h1 q hq).2.2.1, mapPullAt_id_of_eq (h1 q hq).2.2.2.1,
      mapPullAt_id_of_eq (h1 q hq).2.2.2.2⟩) hp
  obtain ⟨a0, a1, a2, a3, a4⟩ := hm
  exact ⟨a0.eq_of_id, a1.eq_of_id, a2.eq_of_id, a3.eq_of_id, a4.eq_of_id⟩

end IdTransport

section IdElongationDef

variable {U : Type} [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ U]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y]
  {ĝ : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U}
  {oU : ManifoldOrientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 4}
  {h : SmoothRiemannianMetric (𝓡 3) Y} {oY : ManifoldOrientation (𝓡 3) Y 3}

/-- **An elongation on the same manifold**: `U = int K` carries the original metric `g` and the
elongated metric `ĝ` (same orientation); they agree off `e(Y × [ε/8, ∞))`, and the end map is
`e = c ∘ (id × neckReparam ε)` for the inner half `c : Y × (-ε, 0) → U` of the isometric neck. -/
structure IdElongation (C : CylindricalEnd U Y ĝ oU h oY)
    (g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U) where
  ε : ℝ
  ε_pos : 0 < ε
  isom : ∀ x, x ∉ C.toFun '' {p | ε / 8 ≤ p.2} → ∀ v w, g.inner x v w = ĝ.inner x v w
  c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (Y × ℝ) U ∞
  src : Set.univ ×ˢ Set.Ioo (-ε) 0 ⊆ c.source
  neck : IsometricNeckOn c h oY g oU (Set.univ ×ˢ Set.Ioo (-ε) 0)
  comp : ∀ p, C.toFun p = c (p.1, neckReparam ε p.2)
  comp_deriv : ∀ p (v : TangentSpace ((𝓡 3).prod 𝓘(ℝ, ℝ)) p),
    C.deriv p v = mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) c
      (p.1, neckReparam ε p.2) (v.1, neckReparamDeriv ε p.2 * v.2)

namespace IdElongation

variable {C : CylindricalEnd U Y ĝ oU h oY} {g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U}

/-- The elongation as an `IsoElongation` with `ι = id`. -/
def toIso (S : IdElongation C g) : IsoElongation C g oU where
  ι := id
  smooth := contMDiff_id
  L := fun x => ContinuousLinearEquiv.refl ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x)
  L_apply := fun x v => by rw [mfderiv_id]; rfl
  orient := fun x => orientation_map_refl_cle _
  ε := S.ε
  ε_pos := S.ε_pos
  isom := fun x hx v w => S.isom x hx v w
  c := S.c
  src := S.src
  neck := S.neck
  comp := S.comp
  comp_deriv := S.comp_deriv

end IdElongation

end IdElongationDef

section IsoNeckL

variable {U : Type} [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ U]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ M]
  {ĝ : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U}
  {oU : ManifoldOrientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 4}
  {h : SmoothRiemannianMetric (𝓡 3) Y} {oY : ManifoldOrientation (𝓡 3) Y 3}
  {C : CylindricalEnd U Y ĝ oU h oY}
  {g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) M}
  {o : ManifoldOrientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) M 4}

namespace IsoElongation

/-- The differential of the neck at a point of its inner half. -/
def neckL (S : IsoElongation C g o) {q : Y × ℝ}
    (hq : q ∈ (Set.univ ×ˢ Set.Ioo (-S.ε) 0 : Set (Y × ℝ))) :
    TangentSpace ((𝓡 3).prod 𝓘(ℝ, ℝ)) q ≃L[ℝ] TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (S.c q) :=
  (S.c.isLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
    (S.src hq)).mfderivToContinuousLinearEquiv (by simp)

theorem neckL_apply (S : IsoElongation C g o) {q : Y × ℝ}
    (hq : q ∈ (Set.univ ×ˢ Set.Ioo (-S.ε) 0 : Set (Y × ℝ)))
    (v : TangentSpace ((𝓡 3).prod 𝓘(ℝ, ℝ)) q) :
    S.neckL hq v = mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) S.c q v := rfl

theorem neckL_iso (S : IsoElongation C g o) {q : Y × ℝ}
    (hq : q ∈ (Set.univ ×ˢ Set.Ioo (-S.ε) 0 : Set (Y × ℝ)))
    (v w : TangentSpace ((𝓡 3).prod 𝓘(ℝ, ℝ)) q) :
    g.inner (S.c q) (S.neckL hq v) (S.neckL hq w) = (productMetric h).inner q v w :=
  S.neck.iso q hq v w

theorem neckL_orient (S : IsoElongation C g o) {q : Y × ℝ}
    (hq : q ∈ (Set.univ ×ˢ Set.Ioo (-S.ε) 0 : Set (Y × ℝ))) :
    Orientation.map (Fin 4) (S.neckL hq).toLinearEquiv
      ((timeFirstOrientation h oY).orientation q) = o.orientation (S.c q) :=
  S.neck.orient q (S.src hq) hq

end IsoElongation

end IsoNeckL

end IndexTheory

end

noncomputable section

open Set Filter Bundle Manifold DifferentialGeometry MeasureTheory
open scoped Manifold ContDiff Topology

namespace IndexTheory

open Collar

section AltZero

theorem altMap_eq_zero_of_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {A : F [⋀^Fin k]→L[ℝ] ℝ} (T : E ≃L[ℝ] F)
    (hA : A.compContinuousLinearMap (T : E →L[ℝ] F) = 0) : A = 0 :=
  altMap_cancel_right T (hA.trans (by ext v; rfl))

end AltZero

section EndUnique

open SpectralEta

variable {U : Type} [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ U]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U}
  {o : ManifoldOrientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 4}
  {h : SmoothRiemannianMetric (𝓡 3) Y} {oY : ManifoldOrientation (𝓡 3) Y 3}

local notation "TupU" => DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 0 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 1 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 2 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 3 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 4

namespace CylindricalEnd

omit [CompactSpace Y] in
theorem slice_pullback_eq_zero (C : CylindricalEnd U Y g o h oY) {k : ℕ}
    (α : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U k) (u : ℝ)
    (hα : ∀ y : Y, α (C.toFun (y, u)) = 0) :
    slice u (DifferentialForm.pullback C.toFun C.contMDiff α) = 0 := by
  apply ContMDiffSection.ext
  intro y
  ext v
  rw [slice_apply_apply, DifferentialForm.pullback_apply, hα y]
  rfl

omit [CompactSpace Y] in
theorem slice_pullback_eq_of_pullAt (C : CylindricalEnd U Y g o h oY) {k : ℕ}
    {w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k}
    {α : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U k} {s : ℝ}
    (hs : ∀ y : Y, C.PullAt w α (y, s)) :
    slice s (DifferentialForm.pullback C.toFun C.contMDiff α) = slice s w := by
  apply ContMDiffSection.ext
  intro y
  ext v
  rw [slice_apply_apply, slice_apply_apply, (C.pullAt_pullback α (y, s)).trans (hs y).symm]

/-- If the end slices of an `Ω⁻` solution vanish at some `s > 0`, they vanish for all `u > 0`. -/
theorem slices_zero_of_slices_zero (C : CylindricalEnd U Y g o h oY) {F : TupU}
    (hF : F ∈ (signatureComplex4 g o).minus) (hD : (signatureComplex4 g o).dirac F = 0) {s : ℝ}
    (hs : 0 < s) (hE0 : C.evenSlices F s = 0) (hO0 : C.oddSlices F s = 0) {u : ℝ} (hu : 0 < u) :
    C.evenSlices F u = 0 ∧ C.oddSlices F u = 0 := by
  have hcoef : ∀ i, inner ℝ (evenSigBasis h oY i) (evenFormToL2 h (C.evenSlices F u)) = 0 ∧
      inner ℝ (evenSigBasis h oY i) (evenFormToL2 h (C.oddSlices F u)) = 0 := by
    intro i
    obtain ⟨e1, e2⟩ := C.endCoef_eq_exp (-1) (Or.inl ⟨hF, rfl⟩) hD i hs hu
    rw [hE0, map_zero, inner_zero_right, zero_mul] at e1
    rw [hO0, map_zero, inner_zero_right, zero_mul] at e2
    exact ⟨e1, e2⟩
  exact ⟨eq_zero_of_evenCoef_eq_zero h oY _ fun i => (hcoef i).1,
    eq_zero_of_evenCoef_eq_zero h oY _ fun i => (hcoef i).2⟩

omit [CompactSpace Y] in
/-- An `Ω⁻` form whose end slices vanish at `u > 0` vanishes at `e(y, u)`. -/
theorem apply_zero_of_slices_zero (C : CylindricalEnd U Y g o h oY) {F : TupU}
    (hF : F ∈ (signatureComplex4 g o).minus) {p : Y × ℝ} (hp : 0 < p.2)
    (hE : C.evenSlices F p.2 = 0) (hO : C.oddSlices F p.2 = 0) :
    F.1 (C.toFun p) = 0 ∧ F.2.1 (C.toFun p) = 0 ∧ F.2.2.1 (C.toFun p) = 0 ∧
      F.2.2.2.1 (C.toFun p) = 0 ∧ F.2.2.2.2 (C.toFun p) = 0 := by
  obtain ⟨ψ, hψ, hP, -⟩ := C.exists_minus_model hF
  have hψ' : ψ ∈ (signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).minus := hψ
  have hO' : (slice p.2 (DifferentialForm.pullback C.toFun C.contMDiff F.2.1),
      -slice p.2 (DifferentialForm.pullback C.toFun C.contMDiff F.2.2.2.1)) = 0 :=
    (evenOddStar h oY).symm.injective (hO.trans (map_zero _).symm)
  have hE' : (slice p.2 (DifferentialForm.pullback C.toFun C.contMDiff F.1),
      slice p.2 (DifferentialForm.pullback C.toFun C.contMDiff F.2.2.1)) = 0 := hE
  have e0 := C.slice_pullback_eq_of_pullAt (s := p.2) fun y => (hP (y, p.2) hp.le).1
  have e1 := C.slice_pullback_eq_of_pullAt (s := p.2) fun y => (hP (y, p.2) hp.le).2.1
  have e2 := C.slice_pullback_eq_of_pullAt (s := p.2) fun y => (hP (y, p.2) hp.le).2.2.1
  have e3 := C.slice_pullback_eq_of_pullAt (s := p.2) fun y => (hP (y, p.2) hp.le).2.2.2.1
  have s0 : slice p.2 ψ.1 = 0 := by rw [← e0]; exact congrArg Prod.fst hE'
  have s2 : slice p.2 ψ.2.2.1 = 0 := by rw [← e2]; exact congrArg Prod.snd hE'
  have s1 : slice p.2 ψ.2.1 = 0 := by rw [← e1]; exact congrArg Prod.fst hO'
  have s3 : slice p.2 ψ.2.2.2.1 = 0 := by
    rw [← e3]
    exact neg_eq_zero.mp (congrArg Prod.snd hO')
  obtain ⟨z0, z1, z2, z3, z4⟩ := minus_apply_eq_zero_of_slices h oY hψ' p.2 s0 s1 s2 s3 p.1
  have hq := hP p hp.le
  exact ⟨MapPullAt.eq_zero_rev (φ := C.toFun) (L := C.deriv) hq.1 z0,
    MapPullAt.eq_zero_rev (φ := C.toFun) (L := C.deriv) hq.2.1 z1,
    MapPullAt.eq_zero_rev (φ := C.toFun) (L := C.deriv) hq.2.2.1 z2,
    MapPullAt.eq_zero_rev (φ := C.toFun) (L := C.deriv) hq.2.2.2.1 z3,
    MapPullAt.eq_zero_rev (φ := C.toFun) (L := C.deriv) hq.2.2.2.2 z4⟩

/-- **Unique continuation along the end**: an `Ω⁻` solution of `D = 0` vanishing off
`e(Y × [T, ∞))` (`T > 0`) vanishes. -/
theorem eq_zero_of_apply_eq_zero_off (C : CylindricalEnd U Y g o h oY) {F : TupU}
    (hF : F ∈ (signatureComplex4 g o).minus) (hD : (signatureComplex4 g o).dirac F = 0) {T : ℝ}
    (hT : 0 < T)
    (hz : ∀ x, x ∉ C.toFun '' {p | T ≤ p.2} → F.1 x = 0 ∧ F.2.1 x = 0 ∧ F.2.2.1 x = 0 ∧
      F.2.2.2.1 x = 0 ∧ F.2.2.2.2 x = 0) :
    F = 0 := by
  have hzE : ∀ y : Y, F.1 (C.toFun (y, T / 2)) = 0 ∧ F.2.1 (C.toFun (y, T / 2)) = 0 ∧
      F.2.2.1 (C.toFun (y, T / 2)) = 0 ∧ F.2.2.2.1 (C.toFun (y, T / 2)) = 0 ∧
      F.2.2.2.2 (C.toFun (y, T / 2)) = 0 := by
    intro y
    refine hz _ ?_
    rintro ⟨p', hp', he⟩
    have h1 := C.isOpenEmbedding.injective he
    have h2 : T ≤ p'.2 := hp'
    rw [h1] at h2
    have h3 : T ≤ T / 2 := h2
    linarith
  have hE0 : C.evenSlices F (T / 2) = 0 := by
    unfold evenSlices
    rw [C.slice_pullback_eq_zero F.1 _ fun y => (hzE y).1,
      C.slice_pullback_eq_zero F.2.2.1 _ fun y => (hzE y).2.2.1, Prod.mk_zero_zero]
  have hO0 : C.oddSlices F (T / 2) = 0 := by
    unfold oddSlices
    rw [C.slice_pullback_eq_zero F.2.1 _ fun y => (hzE y).2.1,
      C.slice_pullback_eq_zero F.2.2.2.1 _ fun y => (hzE y).2.2.2.1, neg_zero,
      Prod.mk_zero_zero, map_zero]
  have hall : ∀ x : U, F.1 x = 0 ∧ F.2.1 x = 0 ∧ F.2.2.1 x = 0 ∧ F.2.2.2.1 x = 0 ∧
      F.2.2.2.2 x = 0 := by
    intro x
    by_cases hx : x ∈ C.toFun '' {p | T ≤ p.2}
    · obtain ⟨p, hp, rfl⟩ := hx
      have hp' : T ≤ p.2 := hp
      have hp0 : 0 < p.2 := lt_of_lt_of_le hT hp'
      obtain ⟨hE, hO⟩ := C.slices_zero_of_slices_zero hF hD (by linarith : (0 : ℝ) < T / 2)
        hE0 hO0 hp0
      exact C.apply_zero_of_slices_zero hF hp0 hE hO
    · exact hz x hx
  exact Prod.ext (ContMDiffSection.ext fun x => (hall x).1)
    (Prod.ext (ContMDiffSection.ext fun x => (hall x).2.1)
      (Prod.ext (ContMDiffSection.ext fun x => (hall x).2.2.1)
        (Prod.ext (ContMDiffSection.ext fun x => (hall x).2.2.2.1)
          (ContMDiffSection.ext fun x => (hall x).2.2.2.2))))

end CylindricalEnd

end EndUnique

section NeckUnique

open SpectralEta

variable {U : Type} [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ U]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ M]
  {ĝ : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U}
  {oU : ManifoldOrientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 4}
  {h : SmoothRiemannianMetric (𝓡 3) Y} {oY : ManifoldOrientation (𝓡 3) Y 3}
  {C : CylindricalEnd U Y ĝ oU h oY}
  {g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) M}
  {o : ManifoldOrientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) M 4}

local notation "TupM" => DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) M 0 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) M 1 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) M 2 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) M 3 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) M 4

namespace IsoElongation

omit [CompactSpace Y] in
theorem slice_collarPull_eq_zero (S : IsoElongation C g o) {k : ℕ}
    (α : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) M k) {δ t : ℝ} (hδ : 0 < δ)
    (hα : ∀ y : Y, α (S.c (y, t)) = 0) :
    slice t (collarPull S.c (neckCut S.ε δ) (S.tsupport_cut_src hδ) α) = 0 := by
  apply ContMDiffSection.ext
  intro y
  ext v
  rw [slice_apply_apply, collarPull_apply_eq_zero_of α (hα y)]
  rfl

omit [CompactSpace Y] in
/-- The value of a form at `c q` vanishes if its cut-off collar pullback does where `χ = 1`. -/
theorem eq_zero_of_collarPull (S : IsoElongation C g o) {k : ℕ}
    (α : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) M k) {δ : ℝ} (hδ : 0 < δ) {q : Y × ℝ}
    (hq1 : -(3 * S.ε / 4) ≤ q.2) (hq2 : q.2 ≤ -δ)
    (h0 : collarPull S.c (neckCut S.ε δ) (S.tsupport_cut_src hδ) α q = 0) :
    α (S.c q) = 0 := by
  have hq : q ∈ (Set.univ ×ˢ Set.Ioo (-S.ε) 0 : Set (Y × ℝ)) :=
    ⟨Set.mem_univ _, by linarith [S.ε_pos], by linarith⟩
  rw [collarPull_apply_of_mem S.c (neckCut S.ε δ) (S.tsupport_cut_src hδ) α (S.src hq),
    neckCut_apply, neckCutProfile_eq_one S.ε_pos hδ hq1 hq2, one_smul] at h0
  exact altMap_eq_zero_of_comp (S.neckL hq) h0

/-- **Unique continuation through the neck**: an `Ω⁻` solution vanishing on `c(Y × {s})` vanishes
on `c(Y × (-3ε/4, 0))`. -/
theorem neck_apply_eq_zero (S : IsoElongation C g o) {f : TupM}
    (hf : f ∈ (signatureComplex4 g o).minus) (hDf : S.DiracZeroOn f) {s : ℝ}
    (hs : s ∈ Set.Ioo (-(3 * S.ε / 4)) (0 : ℝ))
    (hlow : ∀ y : Y, f.1 (S.c (y, s)) = 0 ∧ f.2.1 (S.c (y, s)) = 0 ∧ f.2.2.1 (S.c (y, s)) = 0 ∧
      f.2.2.2.1 (S.c (y, s)) = 0 ∧ f.2.2.2.2 (S.c (y, s)) = 0)
    (y : Y) {t : ℝ} (ht : t ∈ Set.Ioo (-(3 * S.ε / 4)) (0 : ℝ)) :
    f.1 (S.c (y, t)) = 0 ∧ f.2.1 (S.c (y, t)) = 0 ∧ f.2.2.1 (S.c (y, t)) = 0 ∧
      f.2.2.2.1 (S.c (y, t)) = 0 ∧ f.2.2.2.2 (S.c (y, t)) = 0 := by
  have hδs : 0 < -s := by linarith [hs.2]
  have hsδ : s ≤ -(-s) := le_of_eq (neg_neg s).symm
  have hn0 : ∀ i, S.nE f i s = 0 ∧ S.nO f i s = 0 := by
    intro i
    rw [S.nE_eq f i hδs hsδ, S.nO_eq f i hδs hsδ]
    unfold neckEvenSlices neckOddSlices
    refine ⟨?_, ?_⟩
    · rw [S.slice_collarPull_eq_zero f.1 hδs fun y => (hlow y).1,
        S.slice_collarPull_eq_zero f.2.2.1 hδs fun y => (hlow y).2.2.1, Prod.mk_zero_zero,
        map_zero, inner_zero_right]
    · rw [S.slice_collarPull_eq_zero f.2.1 hδs fun y => (hlow y).2.1,
        S.slice_collarPull_eq_zero f.2.2.2.1 hδs fun y => (hlow y).2.2.2.1, neg_zero,
        Prod.mk_zero_zero, map_zero, map_zero, inner_zero_right]
  have hδ : 0 < -t := by linarith [ht.2]
  have htδ : t ≤ -(-t) := le_of_eq (neg_neg t).symm
  have hcE : ∀ i, inner ℝ (evenSigBasis h oY i) (evenFormToL2 h
      (neckEvenSlices S.c (neckCut S.ε (-t)) (S.tsupport_cut_src hδ) f t)) = 0 := by
    intro i
    rw [← S.nE_eq f i hδ htδ, (S.neckCoef_exp hf hDf i hs ht).1, (hn0 i).1, zero_mul]
  have hcO : ∀ i, inner ℝ (evenSigBasis h oY i) (evenFormToL2 h
      (neckOddSlices S.c h oY (neckCut S.ε (-t)) (S.tsupport_cut_src hδ) f t)) = 0 := by
    intro i
    rw [← S.nO_eq f i hδ htδ, (S.neckCoef_exp hf hDf i hs ht).2, (hn0 i).2, zero_mul]
  have hE := eq_zero_of_evenCoef_eq_zero h oY _ hcE
  have hO := eq_zero_of_evenCoef_eq_zero h oY _ hcO
  unfold neckEvenSlices at hE
  unfold neckOddSlices at hO
  have hO' := (evenOddStar h oY).symm.injective (hO.trans (map_zero _).symm)
  have hmem := collarPullT_mem_minus S.neck (tsupport_neckCut S.ε_pos hδ)
    (hχ := S.tsupport_cut_src hδ) hf
  obtain ⟨z0, z1, z2, z3, z4⟩ := minus_apply_eq_zero_of_slices h oY hmem t
    (congrArg Prod.fst hE) (congrArg Prod.fst hO') (congrArg Prod.snd hE)
    (neg_eq_zero.mp (congrArg Prod.snd hO')) y
  have hq1 : -(3 * S.ε / 4) ≤ (y, t).2 := ht.1.le
  exact ⟨S.eq_zero_of_collarPull f.1 hδ hq1 htδ z0, S.eq_zero_of_collarPull f.2.1 hδ hq1 htδ z1,
    S.eq_zero_of_collarPull f.2.2.1 hδ hq1 htδ z2,
    S.eq_zero_of_collarPull f.2.2.2.1 hδ hq1 htδ z3,
    S.eq_zero_of_collarPull f.2.2.2.2 hδ hq1 htδ z4⟩

end IsoElongation

local notation "TupU" => DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 0 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 1 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 2 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 3 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 4

namespace IdElongation

variable {g' : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U}

omit [CompactSpace Y] in
theorem toIso_dirac (S : IdElongation C g') {f : TupU}
    (hD : (signatureComplex4 g' oU).dirac f = 0) : S.toIso.DiracZeroOn f := fun x => by
  show ((signatureComplex4 g' oU).dirac f).1 x = 0 ∧ ((signatureComplex4 g' oU).dirac f).2.1 x = 0 ∧
    ((signatureComplex4 g' oU).dirac f).2.2.1 x = 0 ∧
    ((signatureComplex4 g' oU).dirac f).2.2.2.1 x = 0 ∧
    ((signatureComplex4 g' oU).dirac f).2.2.2.2 x = 0
  rw [hD]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem neckReparam_eighth {ε : ℝ} (hε : 0 < ε) : neckReparam ε (ε / 8) = -(3 * ε / 8) := by
  rw [neckReparam_eq hε (by linarith) le_rfl]
  ring

/-- **Unique continuation through the neck**: an `Ω⁻` solution of `D = 0` (metric `g`) vanishing
off `e(Y × [ε/8, ∞))` vanishes. -/
theorem eq_zero_of_apply_eq_zero_off (S : IdElongation C g') {f : TupU}
    (hf : f ∈ (signatureComplex4 g' oU).minus) (hD : (signatureComplex4 g' oU).dirac f = 0)
    (hz : ∀ x, x ∉ C.toFun '' {p | S.ε / 8 ≤ p.2} → f.1 x = 0 ∧ f.2.1 x = 0 ∧ f.2.2.1 x = 0 ∧
      f.2.2.2.1 x = 0 ∧ f.2.2.2.2 x = 0) :
    f = 0 := by
  have hφ8 := neckReparam_eighth S.ε_pos
  have hlow : ∀ y : Y, f.1 (S.c (y, -(S.ε / 2))) = 0 ∧ f.2.1 (S.c (y, -(S.ε / 2))) = 0 ∧
      f.2.2.1 (S.c (y, -(S.ε / 2))) = 0 ∧ f.2.2.2.1 (S.c (y, -(S.ε / 2))) = 0 ∧
      f.2.2.2.2 (S.c (y, -(S.ε / 2))) = 0 := by
    intro y
    obtain ⟨u, hu⟩ := neckReparam_surjOn (t := -(S.ε / 2)) S.ε_pos
      ⟨by linarith [S.ε_pos], by linarith [S.ε_pos]⟩
    have hu8 : u < S.ε / 8 := by
      by_contra hn
      have := (neckReparam_strictMono S.ε_pos).monotone (not_lt.mp hn)
      rw [hφ8, hu] at this
      linarith [S.ε_pos]
    have hx : S.c (y, -(S.ε / 2)) = C.toFun (y, u) := by rw [S.comp (y, u), hu]
    rw [hx]
    refine hz _ ?_
    rintro ⟨p', hp', he⟩
    have h1 := C.isOpenEmbedding.injective he
    have h2 : S.ε / 8 ≤ p'.2 := hp'
    rw [h1] at h2
    have h3 : S.ε / 8 ≤ u := h2
    linarith
  have hs : -(S.ε / 2) ∈ Set.Ioo (-(3 * S.toIso.ε / 4)) (0 : ℝ) :=
    ⟨by show -(3 * S.ε / 4) < -(S.ε / 2); linarith [S.ε_pos], by linarith [S.ε_pos]⟩
  have hall : ∀ x : U, f.1 x = 0 ∧ f.2.1 x = 0 ∧ f.2.2.1 x = 0 ∧ f.2.2.2.1 x = 0 ∧
      f.2.2.2.2 x = 0 := by
    intro x
    by_cases hx : x ∈ C.toFun '' {p | S.ε / 8 ≤ p.2}
    · obtain ⟨p, hp, rfl⟩ := hx
      have hp' : S.ε / 8 ≤ p.2 := hp
      have h1 := (neckReparam_strictMono S.ε_pos).monotone hp'
      rw [hφ8] at h1
      rw [S.comp p]
      exact S.toIso.neck_apply_eq_zero hf (S.toIso_dirac hD) hs hlow p.1
        ⟨by show -(3 * S.ε / 4) < _; linarith [S.ε_pos], (neckReparam_mem S.ε_pos p.2).2⟩
    · exact hz x hx
  exact Prod.ext (ContMDiffSection.ext fun x => (hall x).1)
    (Prod.ext (ContMDiffSection.ext fun x => (hall x).2.1)
      (Prod.ext (ContMDiffSection.ext fun x => (hall x).2.2.1)
        (Prod.ext (ContMDiffSection.ext fun x => (hall x).2.2.2.1)
          (ContMDiffSection.ext fun x => (hall x).2.2.2.2))))

end IdElongation

end NeckUnique

end IndexTheory

end

noncomputable section

open Set Filter Bundle Manifold DifferentialGeometry MeasureTheory
open scoped Manifold ContDiff Topology

namespace IndexTheory

open Collar

section NeckReparamPull

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

/-- The differential of `id × neckReparam ε` as a family of linear equivalences. -/
def neckReparamL {ε : ℝ} (hε : 0 < ε) (q : Y × ℝ) :
    TangentSpace ((𝓡 3).prod 𝓘(ℝ, ℝ)) q ≃L[ℝ]
      TangentSpace ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Prod.map (id : Y → Y) (neckReparam ε) q) :=
  timeScaleEquiv (neckReparamDeriv ε q.2) (neckReparamDeriv_pos hε q.2).ne'

omit [IsManifold (𝓡 3) ∞ Y] in
theorem neckReparamL_apply {ε : ℝ} (hε : 0 < ε) (q : Y × ℝ)
    (v : TangentSpace ((𝓡 3).prod 𝓘(ℝ, ℝ)) q) :
    neckReparamL hε q v = ((v.1 : EuclideanSpace ℝ (Fin 3)), neckReparamDeriv ε q.2 * v.2) := rfl

theorem mapPullAt_neckReparamMap {ε : ℝ} (hε : 0 < ε) {k : ℕ}
    (w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k) (q : Y × ℝ) :
    MapPullAt (Prod.map (id : Y → Y) (neckReparam ε)) (neckReparamL hε)
      (DifferentialForm.pullback _ (contMDiff_neckReparamMap hε) w) w q :=
  mapPullAt_pullback (contMDiff_neckReparamMap hε) (fun q v => (mfderiv_neckReparamMap hε q v).symm)
    w q

/-- Slices of a pullback by `id × φ` are slices at `φ(u)`. -/
theorem slice_pullback_neckReparamMap {ε : ℝ} (hε : 0 < ε) {k : ℕ}
    (w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k) (u : ℝ) :
    slice u (DifferentialForm.pullback _ (contMDiff_neckReparamMap hε) w) =
      slice (neckReparam ε u) w := by
  apply ContMDiffSection.ext
  intro y
  ext v
  rw [slice_apply_apply, slice_apply_apply, (mapPullAt_neckReparamMap hε w (y, u))]
  show (w (y, neckReparam ε u)) (fun i => neckReparamL hε (y, u) ((v i : EuclideanSpace ℝ (Fin 3)), 0))
    = _
  congr 1
  funext i
  exact Prod.ext rfl (mul_zero _)

end NeckReparamPull

section ReverseSeries

open SpectralEta ModeSeries

variable {U : Type} [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ U]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {ĝ : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U}
  {oU : ManifoldOrientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 4}
  {h : SmoothRiemannianMetric (𝓡 3) Y} {oY : ManifoldOrientation (𝓡 3) Y 3}
  {C : CylindricalEnd U Y ĝ oU h oY} {g' : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U}

local notation "TupU" => DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 0 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 1 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 2 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 3 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 4

/-- The start-up profile of the reverse series: `0` for `t < ε/128 - ε/2`, `1` for
`t ≥ ε/64 - ε/2`. -/
def rStart (ε t : ℝ) : ℝ := seriesStart (ε / 2) (t + ε / 2 - ε / 128)

theorem contDiff_rStart (ε : ℝ) : ContDiff ℝ ∞ (rStart ε) :=
  (contDiff_seriesStart _).comp ((contDiff_id.add contDiff_const).sub contDiff_const)

theorem rStart_of_lt {ε t : ℝ} (hε : 0 < ε) (ht : t < ε / 128 - ε / 2) : rStart ε t = 0 :=
  seriesStart_of_neg (by linarith) (by linarith)

theorem rStart_eq_one {ε t : ℝ} (hε : 0 < ε) (ht : ε / 64 - ε / 2 ≤ t) : rStart ε t = 1 :=
  seriesStart_eq_one (by linarith) (by linarith)

namespace IdElongation

/-- Even end coefficients of `F` at `u = ε/128`. -/
def cE (S : IdElongation C g') (F : TupU) (i : evenSigIdx h oY) : ℝ :=
  inner ℝ (evenSigBasis h oY i) (evenFormToL2 h (C.evenSlices F (S.ε / 128)))

/-- Odd end coefficients of `F` at `u = ε/128`. -/
def cO (S : IdElongation C g') (F : TupU) (i : evenSigIdx h oY) : ℝ :=
  inner ℝ (evenSigBasis h oY i) (evenFormToL2 h (C.oddSlices F (S.ε / 128)))

/-- Even coefficients of the reverse (neck) series. -/
def rA (S : IdElongation C g') (F : TupU) (i : evenSigIdx h oY) (t : ℝ) : ℝ :=
  S.cE F i * (rStart S.ε t * Real.exp (-evenSigEigenvalue h oY i * (t - (S.ε / 128 - S.ε / 2))))

/-- Odd coefficients of the reverse (neck) series. -/
def rB (S : IdElongation C g') (F : TupU) (i : evenSigIdx h oY) (t : ℝ) : ℝ :=
  S.cO F i * (rStart S.ε t * Real.exp (-evenSigEigenvalue h oY i * (t - (S.ε / 128 - S.ε / 2))))

theorem cE_cO_eq_zero (S : IdElongation C g') {F : TupU} (hF : F ∈ C.extKernelMinus)
    {i : evenSigIdx h oY} (hi : evenSigEigenvalue h oY i < 0) : S.cE F i = 0 ∧ S.cO F i = 0 := by
  have hs : (0 : ℝ) < S.ε / 128 := by linarith [S.ε_pos]
  obtain ⟨e1, e2⟩ := C.endCoef_eq_exp (-1) (Or.inl ⟨hF.1, rfl⟩) hF.2.1 i one_pos hs
  obtain ⟨z1, z2⟩ := hF.2.2 i hi
  unfold CylindricalEnd.evenCoef at z1
  unfold CylindricalEnd.oddCoef at z2
  unfold cE cO
  rw [e1, e2, z1, z2, zero_mul]
  exact ⟨rfl, rfl⟩

theorem contDiff_rA (S : IdElongation C g') (F : TupU) (i : evenSigIdx h oY) :
    ContDiff ℝ ∞ (S.rA F i) :=
  contDiff_const.mul ((contDiff_rStart S.ε).mul (Real.contDiff_exp.comp
    (contDiff_const.mul (contDiff_id.sub contDiff_const))))

theorem contDiff_rB (S : IdElongation C g') (F : TupU) (i : evenSigIdx h oY) :
    ContDiff ℝ ∞ (S.rB F i) :=
  contDiff_const.mul ((contDiff_rStart S.ε).mul (Real.contDiff_exp.comp
    (contDiff_const.mul (contDiff_id.sub contDiff_const))))

theorem coeffRapid_rA (S : IdElongation C g') {F : TupU} (hF : F ∈ C.extKernelMinus) :
    CoeffRapid (S.rA F) (evenSigEigenvalue h oY) Set.univ :=
  coeffRapid_cutoff_exp h oY (S.cE F) (fun i => -evenSigEigenvalue h oY i) (contDiff_rStart S.ε)
    (u₀ := S.ε / 128 - S.ε / 2) (fun t ht => rStart_of_lt S.ε_pos ht)
    (fun i hci => by
      by_contra hn
      have hlt : evenSigEigenvalue h oY i < 0 := by linarith [not_le.mp hn]
      exact hci (S.cE_cO_eq_zero hF hlt).1)
    (fun i => by rw [abs_neg])
    (fun N => summable_evenCoef_mul_pow h oY (C.evenSlices F (S.ε / 128)) N)

theorem coeffRapid_rB (S : IdElongation C g') {F : TupU} (hF : F ∈ C.extKernelMinus) :
    CoeffRapid (S.rB F) (evenSigEigenvalue h oY) Set.univ :=
  coeffRapid_cutoff_exp h oY (S.cO F) (fun i => -evenSigEigenvalue h oY i) (contDiff_rStart S.ε)
    (u₀ := S.ε / 128 - S.ε / 2) (fun t ht => rStart_of_lt S.ε_pos ht)
    (fun i hci => by
      by_contra hn
      have hlt : evenSigEigenvalue h oY i < 0 := by linarith [not_le.mp hn]
      exact hci (S.cE_cO_eq_zero hF hlt).2)
    (fun i => by rw [abs_neg])
    (fun N => summable_evenCoef_mul_pow h oY (C.oddSlices F (S.ε / 128)) N)

/-- **The reverse series** `W_K ∈ Ω⁻(Y × ℝ)` (neck coordinate `t`). -/
def serK (S : IdElongation C g') {F : TupU} (hF : F ∈ C.extKernelMinus) :
    DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4 :=
  minusOfTuple h oY (eoTuple h oY (S.contDiff_rA F) (S.coeffRapid_rA hF)
    (S.contDiff_rB F) (S.coeffRapid_rB hF))

theorem serK_mem (S : IdElongation C g') {F : TupU} (hF : F ∈ C.extKernelMinus) :
    S.serK hF ∈ (signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).minus :=
  minusOfTuple_mem_minus h oY _

/-- `W_K` solves `D = 0` for `t > ε/64 - ε/2`. -/
theorem serK_dirac (S : IdElongation C g') {F : TupU} (hF : F ∈ C.extKernelMinus) {t : ℝ}
    (ht : S.ε / 64 - S.ε / 2 < t) (y : Y) :
    let D := (signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).dirac (S.serK hF)
    D.1 (y, t) = 0 ∧ D.2.1 (y, t) = 0 ∧ D.2.2.1 (y, t) = 0 ∧ D.2.2.2.1 (y, t) = 0 ∧
      D.2.2.2.2 (y, t) = 0 := by
  have hev : ∀ᶠ r in nhds t, rStart S.ε r = 1 :=
    Filter.eventually_of_mem (Ioi_mem_nhds ht) fun r hr => rStart_eq_one S.ε_pos (le_of_lt hr)
  have hdA : ∀ i, HasDerivAt (S.rA F i) (-evenSigEigenvalue h oY i * S.rA F i t) t := by
    intro i
    have h1 : HasDerivAt (fun r => S.cE F i *
        Real.exp (-evenSigEigenvalue h oY i * (r - (S.ε / 128 - S.ε / 2))))
        (S.cE F i * (Real.exp (-evenSigEigenvalue h oY i * (t - (S.ε / 128 - S.ε / 2))) *
          (-evenSigEigenvalue h oY i * 1))) t :=
      (((hasDerivAt_id t).sub_const _).const_mul _).exp.const_mul _
    refine (h1.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [hev] with r hr
      unfold rA
      rw [hr, one_mul]
    · unfold rA
      rw [rStart_eq_one S.ε_pos ht.le]
      ring
  have hdB : ∀ i, HasDerivAt (S.rB F i) (-evenSigEigenvalue h oY i * S.rB F i t) t := by
    intro i
    have h1 : HasDerivAt (fun r => S.cO F i *
        Real.exp (-evenSigEigenvalue h oY i * (r - (S.ε / 128 - S.ε / 2))))
        (S.cO F i * (Real.exp (-evenSigEigenvalue h oY i * (t - (S.ε / 128 - S.ε / 2))) *
          (-evenSigEigenvalue h oY i * 1))) t :=
      (((hasDerivAt_id t).sub_const _).const_mul _).exp.const_mul _
    refine (h1.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [hev] with r hr
      unfold rB
      rw [hr, one_mul]
    · unfold rB
      rw [rStart_eq_one S.ε_pos ht.le]
      ring
  exact eoMinus_dirac_eq_zero h oY (S.contDiff_rA F) (S.coeffRapid_rA hF)
    (S.contDiff_rB F) (S.coeffRapid_rB hF) hdA hdB y

/-- The reverse series in the end coordinate `u`: `W_u = (id × φ)^* W_K`. -/
def serU (S : IdElongation C g') {F : TupU} (hF : F ∈ C.extKernelMinus) :
    DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 0 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 1 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3 ×
      DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 4 :=
  pullbackT _ (contMDiff_neckReparamMap S.ε_pos) (S.serK hF)

private theorem rv_coef (S : IdElongation C g') {F : TupU} (hF : F ∈ C.extKernelMinus) {u : ℝ}
    (hu1 : S.ε / 64 ≤ u) (j : evenSigIdx h oY) :
    inner ℝ (evenSigBasis h oY j) (evenFormToL2 h (C.evenSlices F u)) =
      S.rA F j (u - S.ε / 2) ∧
    inner ℝ (evenSigBasis h oY j) (evenFormToL2 h (C.oddSlices F u)) =
      S.rB F j (u - S.ε / 2) := by
  have hs : (0 : ℝ) < S.ε / 128 := by linarith [S.ε_pos]
  have hu : 0 < u := by linarith [S.ε_pos]
  obtain ⟨e1, e2⟩ := C.endCoef_eq_exp (-1) (Or.inl ⟨hF.1, rfl⟩) hF.2.1 j hs hu
  have hst : rStart S.ε (u - S.ε / 2) = 1 := rStart_eq_one S.ε_pos (by linarith)
  refine ⟨?_, ?_⟩
  · rw [e1]
    unfold rA cE
    rw [hst, one_mul]
    congr 2
    ring
  · rw [e2]
    unfold rB cO
    rw [hst, one_mul]
    congr 2
    ring

/-- **The reverse series agrees with `e^*F` on the window** `ε/64 < u < ε/8`. -/
theorem serU_eq (S : IdElongation C g') {F : TupU} (hF : F ∈ C.extKernelMinus) {p : Y × ℝ}
    (hp1 : S.ε / 64 < p.2) (hp2 : p.2 < S.ε / 8) :
    (S.serU hF).1 p = DifferentialForm.pullback C.toFun C.contMDiff F.1 p ∧
      (S.serU hF).2.1 p = DifferentialForm.pullback C.toFun C.contMDiff F.2.1 p ∧
      (S.serU hF).2.2.1 p = DifferentialForm.pullback C.toFun C.contMDiff F.2.2.1 p ∧
      (S.serU hF).2.2.2.1 p = DifferentialForm.pullback C.toFun C.contMDiff F.2.2.2.1 p ∧
      (S.serU hF).2.2.2.2 p = DifferentialForm.pullback C.toFun C.contMDiff F.2.2.2.2 p := by
  obtain ⟨y, u⟩ := p
  simp only at hp1 hp2
  have hu0 : 0 < u := by linarith [S.ε_pos]
  have hφ : neckReparam S.ε u = u - S.ε / 2 :=
    neckReparam_eq S.ε_pos (by linarith [S.ε_pos]) hp2.le
  obtain ⟨ψ, hψ, hP, -⟩ := C.exists_minus_model hF.1
  have hψ' : ψ ∈ (signatureComplex4 (productMetric h) (timeFirstOrientation h oY)).minus := hψ
  have hn1 := normal_modeSeriesForm h _ _ (jetPolyBounded_oddSig_fst h oY) (S.rB F)
    (S.contDiff_rB F) (S.coeffRapid_rB hF)
  have hn2 := normal_modeSeriesForm h _ _ (jetPolyBounded_evenSig_snd h oY) (S.rA F)
    (S.contDiff_rA F) (S.coeffRapid_rA hF)
  have hn3 := normal_modeSeriesForm h _ _ (jetPolyBounded_oddSig_snd h oY) (S.rB F)
    (S.contDiff_rB F) (S.coeffRapid_rB hF)
  obtain ⟨s0, s1, s2, s3⟩ := slices_minusOfTuple h oY (eoTuple h oY (S.contDiff_rA F)
    (S.coeffRapid_rA hF) (S.contDiff_rB F) (S.coeffRapid_rB hF)) hn1 hn2 hn3 (u - S.ε / 2)
  have hcoef := fun j => rv_coef S hF hp1.le j
  have hev : (slice (u - S.ε / 2) (eoTuple h oY (S.contDiff_rA F) (S.coeffRapid_rA hF)
      (S.contDiff_rB F) (S.coeffRapid_rB hF)).1,
      slice (u - S.ε / 2) (eoTuple h oY (S.contDiff_rA F) (S.coeffRapid_rA hF)
      (S.contDiff_rB F) (S.coeffRapid_rB hF)).2.2.1) = C.evenSlices F u := by
    refine sub_eq_zero.mp (eq_zero_of_evenCoef_eq_zero h oY _ fun j => ?_)
    rw [map_sub, inner_sub_right, eoTuple_evenCoef, (hcoef j).1, sub_self]
  have hod : (slice (u - S.ε / 2) (eoTuple h oY (S.contDiff_rA F) (S.coeffRapid_rA hF)
      (S.contDiff_rB F) (S.coeffRapid_rB hF)).2.1,
      slice (u - S.ε / 2) (eoTuple h oY (S.contDiff_rA F) (S.coeffRapid_rA hF)
      (S.contDiff_rB F) (S.coeffRapid_rB hF)).2.2.2) =
      (slice u (DifferentialForm.pullback C.toFun C.contMDiff F.2.1),
        -slice u (DifferentialForm.pullback C.toFun C.contMDiff F.2.2.2.1)) := by
    apply (evenOddStar h oY).symm.injective
    refine sub_eq_zero.mp (eq_zero_of_evenCoef_eq_zero h oY _ fun j => ?_)
    rw [map_sub, inner_sub_right, eoTuple_oddCoef]
    have := (hcoef j).2
    unfold CylindricalEnd.oddSlices at this
    rw [this, sub_self]
  -- slices of `W_u` at `u`
  have w0 : slice u (S.serU hF).1 = slice u ψ.1 := by
    rw [show (S.serU hF).1 = DifferentialForm.pullback _ (contMDiff_neckReparamMap S.ε_pos)
      (S.serK hF).1 from rfl, slice_pullback_neckReparamMap S.ε_pos, hφ,
      ← C.slice_pullback_eq_of_pullAt fun y => (hP (y, u) hu0.le).1]
    exact s0.trans (congrArg Prod.fst hev)
  have w2 : slice u (S.serU hF).2.2.1 = slice u ψ.2.2.1 := by
    rw [show (S.serU hF).2.2.1 = DifferentialForm.pullback _ (contMDiff_neckReparamMap S.ε_pos)
      (S.serK hF).2.2.1 from rfl, slice_pullback_neckReparamMap S.ε_pos, hφ,
      ← C.slice_pullback_eq_of_pullAt fun y => (hP (y, u) hu0.le).2.2.1]
    exact s2.trans (congrArg Prod.snd hev)
  have w1 : slice u (S.serU hF).2.1 = slice u ψ.2.1 := by
    rw [show (S.serU hF).2.1 = DifferentialForm.pullback _ (contMDiff_neckReparamMap S.ε_pos)
      (S.serK hF).2.1 from rfl, slice_pullback_neckReparamMap S.ε_pos, hφ,
      ← C.slice_pullback_eq_of_pullAt fun y => (hP (y, u) hu0.le).2.1]
    exact s1.trans (congrArg Prod.fst hod)
  have w3 : slice u (S.serU hF).2.2.2.1 = slice u ψ.2.2.2.1 := by
    rw [show (S.serU hF).2.2.2.1 = DifferentialForm.pullback _ (contMDiff_neckReparamMap S.ε_pos)
      (S.serK hF).2.2.2.1 from rfl, slice_pullback_neckReparamMap S.ε_pos, hφ,
      ← C.slice_pullback_eq_of_pullAt fun y => (hP (y, u) hu0.le).2.2.2.1]
    exact neg_inj.mp (s3.trans (congrArg Prod.snd hod))
  have hd1 : neckReparamDeriv S.ε u = 1 :=
    neckReparamDeriv_eq_one S.ε_pos (by linarith [S.ε_pos]) hp2
  have hτ := fun y' : Y => minus_apply_of_mapPullAt
    (gN := productMetric h) (oN := timeFirstOrientation h oY)
    (gM := productMetric h) (oM := timeFirstOrientation h oY)
    (φ := Prod.map (id : Y → Y) (neckReparam S.ε)) (L := neckReparamL S.ε_pos) (q := (y', u))
    (fun v w => by
      rw [productMetric_inner, productMetric_inner, neckReparamL_apply, neckReparamL_apply]
      simp only [hd1, one_mul]
      rfl)
    (timeFirstOrientation_map_timeScale h oY (y', u) (neckReparam S.ε u)
      (neckReparamDeriv_pos S.ε_pos u) (neckReparamL S.ε_pos (y', u)).toLinearEquiv
      (fun v => rfl))
    (w := S.serU hF) (α := S.serK hF)
    ⟨mapPullAt_neckReparamMap S.ε_pos _ (y', u), mapPullAt_neckReparamMap S.ε_pos _ (y', u),
      mapPullAt_neckReparamMap S.ε_pos _ (y', u), mapPullAt_neckReparamMap S.ε_pos _ (y', u),
      mapPullAt_neckReparamMap S.ε_pos _ (y', u)⟩ (S.serK_mem hF)
  obtain ⟨z0, z1, z2, z3, z4⟩ := eq_apply_of_slices_of_tau h oY hψ' u hτ w0.symm w1.symm
    w2.symm w3.symm y
  have hq := hP (y, u) hu0.le
  exact ⟨(z0.symm.trans hq.1).trans (C.pullAt_pullback F.1 (y, u)).symm,
    (z1.symm.trans hq.2.1).trans (C.pullAt_pullback F.2.1 (y, u)).symm,
    (z2.symm.trans hq.2.2.1).trans (C.pullAt_pullback F.2.2.1 (y, u)).symm,
    (z3.symm.trans hq.2.2.2.1).trans (C.pullAt_pullback F.2.2.2.1 (y, u)).symm,
    (z4.symm.trans hq.2.2.2.2).trans (C.pullAt_pullback F.2.2.2.2 (y, u)).symm⟩

end IdElongation

end ReverseSeries

end IndexTheory

end

noncomputable section

open Set Filter Bundle Manifold DifferentialGeometry MeasureTheory
open scoped Manifold ContDiff Topology

namespace IndexTheory

open Collar

section SliceCongr

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

theorem slice_eq_of_forall_apply {t : ℝ} {k : ℕ}
    {a b : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k} (hab : ∀ y : Y, a (y, t) = b (y, t)) :
    slice t a = slice t b := by
  apply ContMDiffSection.ext
  intro y
  ext w
  rw [slice_apply_apply, slice_apply_apply, hab y]

end SliceCongr

section ReverseGlue

open SpectralEta ModeSeries

variable {U : Type} [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ U]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {ĝ : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U}
  {oU : ManifoldOrientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 4}
  {h : SmoothRiemannianMetric (𝓡 3) Y} {oY : ManifoldOrientation (𝓡 3) Y 3}
  {C : CylindricalEnd U Y ĝ oU h oY} {g' : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U}

local notation "TupU" => DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 0 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 1 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 2 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 3 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 4

namespace IdElongation

/-- **The reverse gluing**: `f = F + push(ζ (W_u - e^*F))` on `U`, a solution for `g`. -/
def revF (S : IdElongation C g') {F : TupU} (hF : F ∈ C.extKernelMinus) : TupU :=
  (F.1 + C.endPush (S.ε / 8) (smulFun (glueCut S.ε)
      ((S.serU hF).1 - DifferentialForm.pullback C.toFun C.contMDiff F.1)),
    F.2.1 + C.endPush (S.ε / 8) (smulFun (glueCut S.ε)
      ((S.serU hF).2.1 - DifferentialForm.pullback C.toFun C.contMDiff F.2.1)),
    F.2.2.1 + C.endPush (S.ε / 8) (smulFun (glueCut S.ε)
      ((S.serU hF).2.2.1 - DifferentialForm.pullback C.toFun C.contMDiff F.2.2.1)),
    F.2.2.2.1 + C.endPush (S.ε / 8) (smulFun (glueCut S.ε)
      ((S.serU hF).2.2.2.1 - DifferentialForm.pullback C.toFun C.contMDiff F.2.2.2.1)),
    F.2.2.2.2 + C.endPush (S.ε / 8) (smulFun (glueCut S.ε)
      ((S.serU hF).2.2.2.2 - DifferentialForm.pullback C.toFun C.contMDiff F.2.2.2.2)))

theorem revF_pullAt (S : IdElongation C g') {F : TupU} (hF : F ∈ C.extKernelMinus) {p : Y × ℝ}
    (hp : S.ε / 64 < p.2) : C.PullAtAll (S.serU hF) (S.revF hF) p :=
  ⟨C.pullAt_glue S.ε_pos (fun _ h1 h2 => (S.serU_eq hF h1 h2).1) hp,
    C.pullAt_glue S.ε_pos (fun _ h1 h2 => (S.serU_eq hF h1 h2).2.1) hp,
    C.pullAt_glue S.ε_pos (fun _ h1 h2 => (S.serU_eq hF h1 h2).2.2.1) hp,
    C.pullAt_glue S.ε_pos (fun _ h1 h2 => (S.serU_eq hF h1 h2).2.2.2.1) hp,
    C.pullAt_glue S.ε_pos (fun _ h1 h2 => (S.serU_eq hF h1 h2).2.2.2.2) hp⟩

/-- Off `e(Y × [ε/8, ∞))` the reverse gluing is `F`. -/
theorem revF_apply (S : IdElongation C g') {F : TupU} (hF : F ∈ C.extKernelMinus) {x : U}
    (hx : x ∉ C.toFun '' {p | S.ε / 8 ≤ p.2}) :
    (S.revF hF).1 x = F.1 x ∧ (S.revF hF).2.1 x = F.2.1 x ∧ (S.revF hF).2.2.1 x = F.2.2.1 x ∧
      (S.revF hF).2.2.2.1 x = F.2.2.2.1 x ∧ (S.revF hF).2.2.2.2 x = F.2.2.2.2 x :=
  ⟨C.glue_apply_of_notMem S.ε_pos (fun _ h1 h2 => (S.serU_eq hF h1 h2).1) hx,
    C.glue_apply_of_notMem S.ε_pos (fun _ h1 h2 => (S.serU_eq hF h1 h2).2.1) hx,
    C.glue_apply_of_notMem S.ε_pos (fun _ h1 h2 => (S.serU_eq hF h1 h2).2.2.1) hx,
    C.glue_apply_of_notMem S.ε_pos (fun _ h1 h2 => (S.serU_eq hF h1 h2).2.2.2.1) hx,
    C.glue_apply_of_notMem S.ε_pos (fun _ h1 h2 => (S.serU_eq hF h1 h2).2.2.2.2) hx⟩

omit [CompactSpace Y] in
theorem mem_neck_inner (S : IdElongation C g') (p : Y × ℝ) :
    (p.1, neckReparam S.ε p.2) ∈ (Set.univ ×ˢ Set.Ioo (-S.toIso.ε) 0 : Set (Y × ℝ)) :=
  ⟨Set.mem_univ _, neckReparam_mem S.ε_pos p.2⟩

omit [CompactSpace Y] in
/-- **Pulling back along the end is pulling back along the neck**: if `e^*α = (id × φ)^*w` at `p`,
then `c^*α = w` at `(p.1, φ p.2)`. -/
theorem neck_mapPullAt (S : IdElongation C g') {k : ℕ}
    {w : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k}
    {α : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U k} {p : Y × ℝ}
    (hP : C.PullAt (DifferentialForm.pullback _ (contMDiff_neckReparamMap S.ε_pos) w) α p) :
    MapPullAt S.c (fun _ => S.toIso.neckL (q := (p.1, neckReparam S.ε p.2)) (S.mem_neck_inner p)) w α
      (p.1, neckReparam S.ε p.2) := by
  unfold MapPullAt
  apply altMap_cancel_right (neckReparamL S.ε_pos p)
  have e1 := (mapPullAt_neckReparamMap S.ε_pos w p).symm.trans hP
  refine e1.trans ?_
  ext v
  have hv : ∀ i, C.deriv p (v i) =
      S.toIso.neckL (S.mem_neck_inner p) (neckReparamL S.ε_pos p (v i)) :=
    fun i => S.comp_deriv p (v i)
  have hc := congrArg (fun x : U => (α x : EuclideanSpace ℝ (Fin 4) [⋀^Fin k]→L[ℝ] ℝ)
    (fun i => S.toIso.neckL (S.mem_neck_inner p) (neckReparamL S.ε_pos p (v i)))) (S.comp p)
  refine Eq.trans ?_ hc
  show (α (C.toFun p) : EuclideanSpace ℝ (Fin 4) [⋀^Fin k]→L[ℝ] ℝ)
      (fun i => C.deriv p (v i)) = _
  simp only [hv]

/-- The neck pullback of the reverse gluing is the series `W_K` above `t > ε/64 - ε/2`. -/
theorem revF_neck (S : IdElongation C g') {F : TupU} (hF : F ∈ C.extKernelMinus) (y : Y)
    {t : ℝ} (ht1 : S.ε / 64 - S.ε / 2 < t) (ht2 : t < 0) :
    let q : Y × ℝ := (y, t)
    ∃ hq : q ∈ (Set.univ ×ˢ Set.Ioo (-S.toIso.ε) 0 : Set (Y × ℝ)),
      MapPullAt S.c (fun _ => S.toIso.neckL (q := q) hq) (S.serK hF).1 (S.revF hF).1 q ∧
      MapPullAt S.c (fun _ => S.toIso.neckL (q := q) hq) (S.serK hF).2.1 (S.revF hF).2.1 q ∧
      MapPullAt S.c (fun _ => S.toIso.neckL (q := q) hq) (S.serK hF).2.2.1 (S.revF hF).2.2.1 q ∧
      MapPullAt S.c (fun _ => S.toIso.neckL (q := q) hq) (S.serK hF).2.2.2.1 (S.revF hF).2.2.2.1 q ∧
      MapPullAt S.c (fun _ => S.toIso.neckL (q := q) hq) (S.serK hF).2.2.2.2 (S.revF hF).2.2.2.2 q := by
  intro q
  obtain ⟨u, hu⟩ := neckReparam_surjOn (t := t) S.ε_pos ⟨by linarith [S.ε_pos], ht2⟩
  have hu64 : S.ε / 64 < u := by
    by_contra hn
    have := (neckReparam_strictMono S.ε_pos).monotone (not_lt.mp hn)
    rw [neckReparam_eq (u := S.ε / 64) S.ε_pos (by linarith [S.ε_pos]) (by linarith [S.ε_pos]),
      hu] at this
    linarith
  have hP := S.revF_pullAt hF (p := (y, u)) hu64
  subst hu
  exact ⟨S.mem_neck_inner (y, u), S.neck_mapPullAt hP.1, S.neck_mapPullAt hP.2.1,
    S.neck_mapPullAt hP.2.2.1, S.neck_mapPullAt hP.2.2.2.1, S.neck_mapPullAt hP.2.2.2.2⟩

/-- The cut-off collar pullback of the reverse gluing equals `W_K` where `χ = 1`. -/
theorem collarPull_revF (S : IdElongation C g') {F : TupU} (hF : F ∈ C.extKernelMinus)
    {δ : ℝ} (hδ : 0 < δ) {q : Y × ℝ} (hq1 : S.ε / 64 - S.ε / 2 < q.2) (hq2 : q.2 ≤ -δ) :
    collarPull S.c (neckCut S.ε δ) (S.toIso.tsupport_cut_src hδ) (S.revF hF).1 q =
        (S.serK hF).1 q ∧
      collarPull S.c (neckCut S.ε δ) (S.toIso.tsupport_cut_src hδ) (S.revF hF).2.1 q =
        (S.serK hF).2.1 q ∧
      collarPull S.c (neckCut S.ε δ) (S.toIso.tsupport_cut_src hδ) (S.revF hF).2.2.1 q =
        (S.serK hF).2.2.1 q ∧
      collarPull S.c (neckCut S.ε δ) (S.toIso.tsupport_cut_src hδ) (S.revF hF).2.2.2.1 q =
        (S.serK hF).2.2.2.1 q ∧
      collarPull S.c (neckCut S.ε δ) (S.toIso.tsupport_cut_src hδ) (S.revF hF).2.2.2.2 q =
        (S.serK hF).2.2.2.2 q := by
  obtain ⟨y, t⟩ := q
  simp only at hq1 hq2
  obtain ⟨hq, m0, m1, m2, m3, m4⟩ := S.revF_neck hF y hq1 (by linarith)
  have hχ : neckCut (Y := Y) S.ε δ (y, t) = 1 :=
    neckCutProfile_eq_one S.ε_pos hδ (by linarith [S.ε_pos]) hq2
  have key : ∀ {k : ℕ} (a : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U k)
      (b : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) k),
      MapPullAt S.c (fun _ => S.toIso.neckL (q := (y, t)) hq) b a (y, t) →
      collarPull S.c (neckCut S.ε δ) (S.toIso.tsupport_cut_src hδ) a (y, t) = b (y, t) := by
    intro k a b hm
    rw [collarPull_apply_of_mem S.c (neckCut S.ε δ) (S.toIso.tsupport_cut_src hδ) a (S.src hq),
      hχ, one_smul]
    exact hm.symm
  exact ⟨key _ _ m0, key _ _ m1, key _ _ m2, key _ _ m3, key _ _ m4⟩

/-- **`f ∈ Ω⁻`** for the original metric. -/
theorem revF_mem_minus (S : IdElongation C g') {F : TupU} (hF : F ∈ C.extKernelMinus) :
    S.revF hF ∈ (signatureComplex4 g' oU).minus := by
  rw [StarComplex4.Data.mem_minus]
  have key : ∀ x : U,
      ((signatureComplex4 g' oU).tau (S.revF hF)).1 x = (-S.revF hF).1 x ∧
        ((signatureComplex4 g' oU).tau (S.revF hF)).2.1 x = (-S.revF hF).2.1 x ∧
        ((signatureComplex4 g' oU).tau (S.revF hF)).2.2.1 x = (-S.revF hF).2.2.1 x ∧
        ((signatureComplex4 g' oU).tau (S.revF hF)).2.2.2.1 x = (-S.revF hF).2.2.2.1 x ∧
        ((signatureComplex4 g' oU).tau (S.revF hF)).2.2.2.2 x = (-S.revF hF).2.2.2.2 x := by
    intro x
    by_cases hx : x ∈ C.toFun '' {p | S.ε / 8 ≤ p.2}
    · obtain ⟨p, hp, rfl⟩ := hx
      have hp' : S.ε / 8 ≤ p.2 := hp
      have hP := S.revF_pullAt hF (p := p) (by linarith [S.ε_pos])
      rw [S.comp p]
      exact minus_apply_of_mapPullAt_rev (φ := S.c)
        (L := fun _ => S.toIso.neckL (q := (p.1, neckReparam S.ε p.2)) (S.mem_neck_inner p))
        (S.toIso.neckL_iso (S.mem_neck_inner p)) (S.toIso.neckL_orient (S.mem_neck_inner p))
        ⟨S.neck_mapPullAt hP.1, S.neck_mapPullAt hP.2.1, S.neck_mapPullAt hP.2.2.1,
          S.neck_mapPullAt hP.2.2.2.1, S.neck_mapPullAt hP.2.2.2.2⟩ (S.serK_mem hF)
    · obtain ⟨e0, e1, e2, e3, e4⟩ := S.revF_apply hF hx
      exact minus_apply_of_mapPullAt_rev (gN := ĝ) (oN := oU) (gM := g') (oM := oU)
        (φ := (id : U → U)) (L := fun q => ContinuousLinearEquiv.refl ℝ _)
        (fun v w => S.isom x hx v w) (orientation_map_refl_cle _)
        ⟨mapPullAt_id_of_eq e0.symm, mapPullAt_id_of_eq e1.symm, mapPullAt_id_of_eq e2.symm,
          mapPullAt_id_of_eq e3.symm, mapPullAt_id_of_eq e4.symm⟩ hF.1
  exact Prod.ext (ContMDiffSection.ext fun x => (key x).1)
    (Prod.ext (ContMDiffSection.ext fun x => (key x).2.1)
      (Prod.ext (ContMDiffSection.ext fun x => (key x).2.2.1)
        (Prod.ext (ContMDiffSection.ext fun x => (key x).2.2.2.1)
          (ContMDiffSection.ext fun x => (key x).2.2.2.2))))

/-- **`D f = 0`** for the original metric. -/
theorem revF_dirac (S : IdElongation C g') {F : TupU} (hF : F ∈ C.extKernelMinus) :
    (signatureComplex4 g' oU).dirac (S.revF hF) = 0 := by
  have key : ∀ x : U,
      ((signatureComplex4 g' oU).dirac (S.revF hF)).1 x = 0 ∧
        ((signatureComplex4 g' oU).dirac (S.revF hF)).2.1 x = 0 ∧
        ((signatureComplex4 g' oU).dirac (S.revF hF)).2.2.1 x = 0 ∧
        ((signatureComplex4 g' oU).dirac (S.revF hF)).2.2.2.1 x = 0 ∧
        ((signatureComplex4 g' oU).dirac (S.revF hF)).2.2.2.2 x = 0 := by
    intro x
    by_cases hx : x ∈ C.toFun '' {p | S.ε / 8 ≤ p.2}
    · obtain ⟨p, hp, rfl⟩ := hx
      have hp' : S.ε / 8 ≤ p.2 := hp
      have h1 := (neckReparam_strictMono S.ε_pos).monotone hp'
      rw [neckReparam_eighth S.ε_pos] at h1
      have hneg := (neckReparam_mem S.ε_pos p.2).2
      set t := neckReparam S.ε p.2 with ht
      have hδ : 0 < -t / 2 := by linarith
      have hO : IsOpen (Set.univ ×ˢ Set.Ioo (S.ε / 64 - S.ε / 2) (-(-t / 2)) : Set (Y × ℝ)) :=
        isOpen_univ.prod isOpen_Ioo
      have hqO : (p.1, t) ∈ (Set.univ ×ˢ Set.Ioo (S.ε / 64 - S.ε / 2) (-(-t / 2)) :
          Set (Y × ℝ)) := ⟨Set.mem_univ _, by linarith [S.ε_pos], by linarith⟩
      have hOS : (Set.univ ×ˢ Set.Ioo (S.ε / 64 - S.ε / 2) (-(-t / 2)) : Set (Y × ℝ)) ⊆
          S.c.source :=
        fun q hq => S.src ⟨Set.mem_univ _, by linarith [hq.2.1, S.ε_pos], by linarith [hq.2.2]⟩
      have hχ1 : ∀ q ∈ (Set.univ ×ˢ Set.Ioo (S.ε / 64 - S.ε / 2) (-(-t / 2)) : Set (Y × ℝ)),
          neckCut S.ε (-t / 2) q = 1 := fun q hq =>
        neckCutProfile_eq_one S.ε_pos hδ (by linarith [hq.2.1, S.ε_pos]) hq.2.2.le
      have hcd := collarPullT_dirac_apply S.neck (tsupport_neckCut S.ε_pos hδ)
        (hχ := S.toIso.tsupport_cut_src hδ) hO hOS hχ1 (S.revF hF) hqO
      obtain ⟨l0, l1, l2, l3, l4⟩ := dirac_apply_eq_of_eqOn (gN := productMetric h) (gM := productMetric h)
        (oN := timeFirstOrientation h oY) hO (fun _ _ _ _ => rfl)
        (w := collarPullT S.c (neckCut S.ε (-t / 2)) (S.toIso.tsupport_cut_src hδ) (S.revF hF))
        (α := S.serK hF)
        (fun q hq => S.collarPull_revF hF hδ hq.2.1 hq.2.2.le) hqO
      obtain ⟨z0, z1, z2, z3, z4⟩ := S.serK_dirac hF (t := t) (by linarith [S.ε_pos]) p.1
      have hq1 : -(3 * S.toIso.ε / 4) ≤ (p.1, t).2 := by
        show -(3 * S.ε / 4) ≤ t
        linarith [S.ε_pos]
      have hq2 : (p.1, t).2 ≤ -(-t / 2) := by show t ≤ -(-t / 2); linarith
      rw [S.comp p]
      exact ⟨S.toIso.eq_zero_of_collarPull _ hδ hq1 hq2 ((hcd.1.symm.trans l0).trans z0),
        S.toIso.eq_zero_of_collarPull _ hδ hq1 hq2 ((hcd.2.1.symm.trans l1).trans z1),
        S.toIso.eq_zero_of_collarPull _ hδ hq1 hq2 ((hcd.2.2.1.symm.trans l2).trans z2),
        S.toIso.eq_zero_of_collarPull _ hδ hq1 hq2 ((hcd.2.2.2.1.symm.trans l3).trans z3),
        S.toIso.eq_zero_of_collarPull _ hδ hq1 hq2 ((hcd.2.2.2.2.symm.trans l4).trans z4)⟩
    · have hW : IsOpen (C.toFun '' {p | S.ε / 8 ≤ p.2})ᶜ :=
        (C.isClosed_image_Ici (S.ε / 8)).isOpen_compl
      obtain ⟨d0, d1, d2, d3, d4⟩ := dirac_apply_eq_of_eqOn (gN := ĝ) (gM := g') (oN := oU) hW
        (fun q hq v w => S.isom q hq v w) (w := F) (α := S.revF hF)
        (fun q hq => by
          obtain ⟨e0, e1, e2, e3, e4⟩ := S.revF_apply hF hq
          exact ⟨e0.symm, e1.symm, e2.symm, e3.symm, e4.symm⟩) hx
      have hD0 := hF.2.1
      rw [hD0] at d0 d1 d2 d3 d4
      exact ⟨d0.symm, d1.symm, d2.symm, d3.symm, d4.symm⟩
  exact Prod.ext (ContMDiffSection.ext fun x => (key x).1)
    (Prod.ext (ContMDiffSection.ext fun x => (key x).2.1)
      (Prod.ext (ContMDiffSection.ext fun x => (key x).2.2.1)
        (Prod.ext (ContMDiffSection.ext fun x => (key x).2.2.2.1)
          (ContMDiffSection.ext fun x => (key x).2.2.2.2))))

/-- Near `∂K` the neck coefficients of the reverse gluing are those of `W_K`. -/
theorem revF_neckCoef (S : IdElongation C g') {F : TupU} (hF : F ∈ C.extKernelMinus)
    (i : evenSigIdx h oY) {t : ℝ} (ht1 : S.ε / 64 - S.ε / 2 < t) (ht2 : t < 0) :
    S.toIso.nE (S.revF hF) i t = S.rA F i t ∧ S.toIso.nO (S.revF hF) i t = S.rB F i t := by
  have hδ : 0 < -t := by linarith
  have htδ : t ≤ -(-t) := le_of_eq (neg_neg t).symm
  have hn1 := normal_modeSeriesForm h _ _ (jetPolyBounded_oddSig_fst h oY) (S.rB F)
    (S.contDiff_rB F) (S.coeffRapid_rB hF)
  have hn2 := normal_modeSeriesForm h _ _ (jetPolyBounded_evenSig_snd h oY) (S.rA F)
    (S.contDiff_rA F) (S.coeffRapid_rA hF)
  have hn3 := normal_modeSeriesForm h _ _ (jetPolyBounded_oddSig_snd h oY) (S.rB F)
    (S.contDiff_rB F) (S.coeffRapid_rB hF)
  obtain ⟨s0, s1, s2, s3⟩ := slices_minusOfTuple h oY (eoTuple h oY (S.contDiff_rA F)
    (S.coeffRapid_rA hF) (S.contDiff_rB F) (S.coeffRapid_rB hF)) hn1 hn2 hn3 t
  have hc := fun y : Y => S.collarPull_revF hF hδ (q := (y, t)) ht1 htδ
  have c0 : slice t (collarPull S.toIso.c (neckCut S.toIso.ε (-t)) (S.toIso.tsupport_cut_src hδ)
      (S.revF hF).1) = slice t (S.serK hF).1 :=
    slice_eq_of_forall_apply fun y => (hc y).1
  have c1 : slice t (collarPull S.toIso.c (neckCut S.toIso.ε (-t)) (S.toIso.tsupport_cut_src hδ)
      (S.revF hF).2.1) = slice t (S.serK hF).2.1 :=
    slice_eq_of_forall_apply fun y => (hc y).2.1
  have c2 : slice t (collarPull S.toIso.c (neckCut S.toIso.ε (-t)) (S.toIso.tsupport_cut_src hδ)
      (S.revF hF).2.2.1) = slice t (S.serK hF).2.2.1 :=
    slice_eq_of_forall_apply fun y => (hc y).2.2.1
  have c3 : slice t (collarPull S.toIso.c (neckCut S.toIso.ε (-t)) (S.toIso.tsupport_cut_src hδ)
      (S.revF hF).2.2.2.1) = slice t (S.serK hF).2.2.2.1 :=
    slice_eq_of_forall_apply fun y => (hc y).2.2.2.1
  refine ⟨?_, ?_⟩
  · rw [S.toIso.nE_eq _ i hδ htδ]
    unfold neckEvenSlices
    rw [c0, c2]
    exact (congrArg (fun x => inner ℝ (evenSigBasis h oY i) (evenFormToL2 h x))
      (Prod.ext s0 s2)).trans (eoTuple_evenCoef h oY _ _ _ _ i t)
  · rw [S.toIso.nO_eq _ i hδ htδ]
    unfold neckOddSlices
    rw [c1, c3]
    exact (congrArg (fun x => inner ℝ (evenSigBasis h oY i) (evenFormToL2 h
      ((evenOddStar h oY).symm x))) (Prod.ext s1 s3)).trans (eoTuple_oddCoef h oY _ _ _ _ i t)

/-- **The APS condition** for the reverse gluing. -/
theorem revF_aps (S : IdElongation C g') {F : TupU} (hF : F ∈ C.extKernelMinus) :
    S.toIso.APSMinus (S.revF hF) := by
  intro i hi
  obtain ⟨z1, z2⟩ := S.cE_cO_eq_zero hF hi
  have hev : Set.Ioo (S.ε / 64 - S.ε / 2) (0 : ℝ) ∈ nhdsWithin (0 : ℝ) (Set.Iio 0) :=
    Ioo_mem_nhdsLT (by linarith [S.ε_pos])
  refine ⟨tendsto_const_nhds.congr' (Filter.eventually_of_mem hev fun t ht => ?_),
    tendsto_const_nhds.congr' (Filter.eventually_of_mem hev fun t ht => ?_)⟩
  · rw [(S.revF_neckCoef hF i ht.1 ht.2).1]
    unfold rA
    rw [z1, zero_mul]
  · rw [(S.revF_neckCoef hF i ht.1 ht.2).2]
    unfold rB
    rw [z2, zero_mul]

end IdElongation

end ReverseGlue

end IndexTheory

end

noncomputable section

open Set Filter Bundle Manifold DifferentialGeometry MeasureTheory
open scoped Manifold ContDiff Topology

namespace IndexTheory

open Collar

section CollarPullLinear

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {M : Type*} [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M]
  (c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EM) (Y × ℝ) M ∞)
  (χ : C^∞⟮(𝓡 3).prod 𝓘(ℝ, ℝ), Y × ℝ; 𝓘(ℝ), ℝ⟯) (hχ : tsupport χ ⊆ c.source)

omit [T2Space Y] in
theorem collarPull_add {k : ℕ} (β β' : DifferentialForm 𝓘(ℝ, EM) M k) :
    collarPull c χ hχ (β + β') = collarPull c χ hχ β + collarPull c χ hχ β' := by
  apply ContMDiffSection.ext
  intro p
  by_cases hp : p ∈ c.source
  · rw [DifferentialForm.add_apply, collarPull_apply_of_mem c χ hχ _ hp,
      collarPull_apply_of_mem c χ hχ _ hp, collarPull_apply_of_mem c χ hχ _ hp,
      DifferentialForm.add_apply]
    ext v
    simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.compContinuousLinearMap_apply, smul_eq_mul]
    ring
  · have h0 : χ p = 0 := by
      by_contra hne
      exact hp (hχ (subset_tsupport _ hne))
    rw [DifferentialForm.add_apply, collarPull_apply_of_eq_zero c χ hχ _ h0,
      collarPull_apply_of_eq_zero c χ hχ _ h0, collarPull_apply_of_eq_zero c χ hχ _ h0, add_zero]

omit [T2Space Y] in
theorem collarPull_smul {k : ℕ} (r : ℝ) (β : DifferentialForm 𝓘(ℝ, EM) M k) :
    collarPull c χ hχ (r • β) = r • collarPull c χ hχ β := by
  apply ContMDiffSection.ext
  intro p
  by_cases hp : p ∈ c.source
  · rw [DifferentialForm.smul_apply, collarPull_apply_of_mem c χ hχ _ hp,
      collarPull_apply_of_mem c χ hχ _ hp, DifferentialForm.smul_apply]
    ext v
    simp only [ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.compContinuousLinearMap_apply, smul_eq_mul]
    ring
  · have h0 : χ p = 0 := by
      by_contra hne
      exact hp (hχ (subset_tsupport _ hne))
    rw [DifferentialForm.smul_apply, collarPull_apply_of_eq_zero c χ hχ _ h0,
      collarPull_apply_of_eq_zero c χ hχ _ h0, smul_zero]

omit [T2Space Y] in
theorem neckEvenSlices_add (φ φ' : DifferentialForm 𝓘(ℝ, EM) M 0 × DifferentialForm 𝓘(ℝ, EM) M 1 ×
      DifferentialForm 𝓘(ℝ, EM) M 2 × DifferentialForm 𝓘(ℝ, EM) M 3 ×
      DifferentialForm 𝓘(ℝ, EM) M 4) (t : ℝ) :
    neckEvenSlices c χ hχ (φ + φ') t = neckEvenSlices c χ hχ φ t + neckEvenSlices c χ hχ φ' t := by
  unfold neckEvenSlices
  simp only [Prod.fst_add, Prod.snd_add, collarPull_add, slice_add, Prod.mk_add_mk]

omit [T2Space Y] in
theorem neckEvenSlices_smul (r : ℝ)
    (φ : DifferentialForm 𝓘(ℝ, EM) M 0 × DifferentialForm 𝓘(ℝ, EM) M 1 ×
      DifferentialForm 𝓘(ℝ, EM) M 2 × DifferentialForm 𝓘(ℝ, EM) M 3 ×
      DifferentialForm 𝓘(ℝ, EM) M 4) (t : ℝ) :
    neckEvenSlices c χ hχ (r • φ) t = r • neckEvenSlices c χ hχ φ t := by
  unfold neckEvenSlices
  simp only [Prod.smul_fst, Prod.smul_snd, collarPull_smul, slice_smul, Prod.smul_mk]

omit [T2Space Y] in
theorem neckOddSlices_add (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)
    (φ φ' : DifferentialForm 𝓘(ℝ, EM) M 0 × DifferentialForm 𝓘(ℝ, EM) M 1 ×
      DifferentialForm 𝓘(ℝ, EM) M 2 × DifferentialForm 𝓘(ℝ, EM) M 3 ×
      DifferentialForm 𝓘(ℝ, EM) M 4) (t : ℝ) :
    neckOddSlices c h oY χ hχ (φ + φ') t =
      neckOddSlices c h oY χ hχ φ t + neckOddSlices c h oY χ hχ φ' t := by
  unfold neckOddSlices
  rw [← map_add]
  congr 1
  simp only [Prod.fst_add, Prod.snd_add, collarPull_add, slice_add, Prod.mk_add_mk, neg_add]

omit [T2Space Y] in
theorem neckOddSlices_smul (h : SmoothRiemannianMetric (𝓡 3) Y)
    (oY : ManifoldOrientation (𝓡 3) Y 3) (r : ℝ)
    (φ : DifferentialForm 𝓘(ℝ, EM) M 0 × DifferentialForm 𝓘(ℝ, EM) M 1 ×
      DifferentialForm 𝓘(ℝ, EM) M 2 × DifferentialForm 𝓘(ℝ, EM) M 3 ×
      DifferentialForm 𝓘(ℝ, EM) M 4) (t : ℝ) :
    neckOddSlices c h oY χ hχ (r • φ) t = r • neckOddSlices c h oY χ hχ φ t := by
  unfold neckOddSlices
  rw [← map_smul]
  congr 1
  simp only [Prod.smul_fst, Prod.smul_snd, collarPull_smul, slice_smul, Prod.smul_mk, smul_neg]

end CollarPullLinear

section NeckCoefLinear

open SpectralEta

variable {U : Type} [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ U]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ M]
  {ĝ : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U}
  {oU : ManifoldOrientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 4}
  {h : SmoothRiemannianMetric (𝓡 3) Y} {oY : ManifoldOrientation (𝓡 3) Y 3}
  {C : CylindricalEnd U Y ĝ oU h oY}
  {g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) M}
  {o : ManifoldOrientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) M 4}

local notation "TupM" => DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) M 0 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) M 1 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) M 2 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) M 3 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) M 4

private theorem ncl_inner_smul (b : evenSigIdx h oY) (r : ℝ)
    (x : DifferentialForm (𝓡 3) Y 0 × DifferentialForm (𝓡 3) Y 2) :
    inner ℝ (evenSigBasis h oY b) (evenFormToL2 h (r • x)) =
      r * inner ℝ (evenSigBasis h oY b) (evenFormToL2 h x) :=
  (map_smul ((innerₛₗ ℝ (evenSigBasis h oY b)).comp (evenFormToL2 h)) r x).trans (smul_eq_mul _ _)

namespace IsoElongation

theorem nE_add (S : IsoElongation C g o) (f f' : TupM) (i : evenSigIdx h oY) (t : ℝ) :
    S.nE (f + f') i t = S.nE f i t + S.nE f' i t := by
  unfold nE
  split_ifs
  · rw [neckEvenSlices_add, map_add, inner_add_right]
  · rw [add_zero]

theorem nO_add (S : IsoElongation C g o) (f f' : TupM) (i : evenSigIdx h oY) (t : ℝ) :
    S.nO (f + f') i t = S.nO f i t + S.nO f' i t := by
  unfold nO
  split_ifs
  · rw [neckOddSlices_add, map_add, inner_add_right]
  · rw [add_zero]

theorem nE_smul (S : IsoElongation C g o) (r : ℝ) (f : TupM) (i : evenSigIdx h oY) (t : ℝ) :
    S.nE (r • f) i t = r * S.nE f i t := by
  unfold nE
  split_ifs
  · rw [neckEvenSlices_smul, ncl_inner_smul]
  · rw [mul_zero]

theorem nO_smul (S : IsoElongation C g o) (r : ℝ) (f : TupM) (i : evenSigIdx h oY) (t : ℝ) :
    S.nO (r • f) i t = r * S.nO f i t := by
  unfold nO
  split_ifs
  · rw [neckOddSlices_smul, ncl_inner_smul]
  · rw [mul_zero]

end IsoElongation

end NeckCoefLinear

section KSideSpace

open SpectralEta

variable {U : Type} [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ U]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {ĝ : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U}
  {oU : ManifoldOrientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 4}
  {h : SmoothRiemannianMetric (𝓡 3) Y} {oY : ManifoldOrientation (𝓡 3) Y 3}
  {C : CylindricalEnd U Y ĝ oU h oY} {g' : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U}

local notation "TupU" => DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 0 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 1 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 2 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 3 ×
      DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 4

private local instance ksAddCommGroup : AddCommGroup TupU := inferInstance
private local instance ksModule : Module ℝ TupU := inferInstance

namespace IdElongation

/-- **The K-side space (`Ω⁻`)**: `Ω⁻` solutions of `Df = 0` for the original metric on `int K`
satisfying the APS condition at `∂K` (the neck coefficients of the modes with `λ < 0` tend to `0`). -/
def kerAPSMinus (S : IdElongation C g') : Submodule ℝ TupU where
  carrier := {f | f ∈ (signatureComplex4 g' oU).minus ∧ (signatureComplex4 g' oU).dirac f = 0 ∧
    S.toIso.APSMinus f}
  zero_mem' := by
    refine ⟨zero_mem _, map_zero _, fun i _ => ?_⟩
    have hE : S.toIso.nE 0 i = fun _ => 0 := funext fun t => by
      have := S.toIso.nE_smul 0 0 i t
      rwa [zero_smul, zero_mul] at this
    have hO : S.toIso.nO 0 i = fun _ => 0 := funext fun t => by
      have := S.toIso.nO_smul 0 0 i t
      rwa [zero_smul, zero_mul] at this
    rw [hE, hO]
    exact ⟨tendsto_const_nhds, tendsto_const_nhds⟩
  add_mem' {f f'} hf hf' := by
    refine ⟨add_mem hf.1 hf'.1, by rw [map_add, hf.2.1, hf'.2.1, add_zero], fun i hi => ?_⟩
    have hE : S.toIso.nE (f + f') i = fun t => S.toIso.nE f i t + S.toIso.nE f' i t :=
      funext fun t => S.toIso.nE_add f f' i t
    have hO : S.toIso.nO (f + f') i = fun t => S.toIso.nO f i t + S.toIso.nO f' i t :=
      funext fun t => S.toIso.nO_add f f' i t
    rw [hE, hO]
    have h1 := (hf.2.2 i hi).1.add (hf'.2.2 i hi).1
    have h2 := (hf.2.2 i hi).2.add (hf'.2.2 i hi).2
    rw [add_zero] at h1 h2
    exact ⟨h1, h2⟩
  smul_mem' r f hf := by
    refine ⟨Submodule.smul_mem _ r hf.1, by rw [map_smul, hf.2.1, smul_zero], fun i hi => ?_⟩
    have hE : S.toIso.nE (r • f) i = fun t => r * S.toIso.nE f i t :=
      funext fun t => S.toIso.nE_smul r f i t
    have hO : S.toIso.nO (r • f) i = fun t => r * S.toIso.nO f i t :=
      funext fun t => S.toIso.nO_smul r f i t
    rw [hE, hO]
    have h1 := (hf.2.2 i hi).1.const_mul r
    have h2 := (hf.2.2 i hi).2.const_mul r
    rw [mul_zero] at h1 h2
    exact ⟨h1, h2⟩

omit [CompactSpace Y] in
theorem pullU_apply (S : IdElongation C g') (f : TupU) (x : U) :
    (S.toIso.pullU f).1 x = f.1 x ∧ (S.toIso.pullU f).2.1 x = f.2.1 x ∧
      (S.toIso.pullU f).2.2.1 x = f.2.2.1 x ∧ (S.toIso.pullU f).2.2.2.1 x = f.2.2.2.1 x ∧
      (S.toIso.pullU f).2.2.2.2 x = f.2.2.2.2 x :=
  ⟨(S.toIso.mapPullAt_pullU f.1 x).trans rfl, (S.toIso.mapPullAt_pullU f.2.1 x).trans rfl,
    (S.toIso.mapPullAt_pullU f.2.2.1 x).trans rfl, (S.toIso.mapPullAt_pullU f.2.2.2.1 x).trans rfl,
    (S.toIso.mapPullAt_pullU f.2.2.2.2 x).trans rfl⟩

/-- The glued form of a K-side solution. -/
def glue (S : IdElongation C g') (f : S.kerAPSMinus) : TupU :=
  S.toIso.glueF f.2.1 (S.toIso_dirac f.2.2.1) f.2.2.2

theorem glue_mem (S : IdElongation C g') (f : S.kerAPSMinus) : S.glue f ∈ C.extKernelMinus :=
  S.toIso.glueF_mem_ext _ _ _

theorem glue_apply (S : IdElongation C g') (f : S.kerAPSMinus) {x : U}
    (hx : x ∉ C.toFun '' {p | S.ε / 8 ≤ p.2}) :
    (S.glue f).1 x = (f : TupU).1 x ∧ (S.glue f).2.1 x = (f : TupU).2.1 x ∧
      (S.glue f).2.2.1 x = (f : TupU).2.2.1 x ∧ (S.glue f).2.2.2.1 x = (f : TupU).2.2.2.1 x ∧
      (S.glue f).2.2.2.2 x = (f : TupU).2.2.2.2 x := by
  obtain ⟨e0, e1, e2, e3, e4⟩ := S.toIso.glueF_apply f.2.1 (S.toIso_dirac f.2.2.1) f.2.2.2 hx
  obtain ⟨p0, p1, p2, p3, p4⟩ := S.pullU_apply (f : TupU) x
  exact ⟨e0.trans p0, e1.trans p1, e2.trans p2, e3.trans p3, e4.trans p4⟩

omit [T2Space Y] [CompactSpace Y] in
private theorem ks_sub_apply {k : ℕ} {a b : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U k}
    {x : U} (hab : a x = b x) : (a - b) x = 0 := by
  rw [DifferentialForm.sub_apply, hab]
  ext v
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  show _ = (0 : ℝ)
  ring

/-- Two extended solutions that agree off `e(Y × [ε/8, ∞))` are equal. -/
theorem ext_eq_of_apply_eq (S : IdElongation C g') {F F' : TupU} (hF : F ∈ C.extKernelMinus)
    (hF' : F' ∈ C.extKernelMinus)
    (h1 : ∀ x, x ∉ C.toFun '' {p | S.ε / 8 ≤ p.2} → F.1 x = F'.1 x ∧ F.2.1 x = F'.2.1 x ∧
      F.2.2.1 x = F'.2.2.1 x ∧ F.2.2.2.1 x = F'.2.2.2.1 x ∧ F.2.2.2.2 x = F'.2.2.2.2 x) :
    F = F' := by
  have hm := sub_mem hF hF'
  refine sub_eq_zero.mp (C.eq_zero_of_apply_eq_zero_off hm.1 hm.2.1 (T := S.ε / 8)
    (by linarith [S.ε_pos]) fun x hx => ?_)
  obtain ⟨e0, e1, e2, e3, e4⟩ := h1 x hx
  exact ⟨ks_sub_apply e0, ks_sub_apply e1, ks_sub_apply e2, ks_sub_apply e3, ks_sub_apply e4⟩

/-- The gluing map into forms on `U` (linear). -/
def glueLinU (S : IdElongation C g') : S.kerAPSMinus →ₗ[ℝ] TupU where
  toFun f := S.glue f
  map_add' f f' := by
    refine S.ext_eq_of_apply_eq (S.glue_mem _) (add_mem (S.glue_mem f) (S.glue_mem f'))
      fun x hx => ?_
    obtain ⟨a0, a1, a2, a3, a4⟩ := S.glue_apply (f + f') hx
    obtain ⟨b0, b1, b2, b3, b4⟩ := S.glue_apply f hx
    obtain ⟨c0, c1, c2, c3, c4⟩ := S.glue_apply f' hx
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [a0]; show _ = (S.glue f).1 x + (S.glue f').1 x; rw [b0, c0]; rfl
    · rw [a1]; show _ = (S.glue f).2.1 x + (S.glue f').2.1 x; rw [b1, c1]; rfl
    · rw [a2]; show _ = (S.glue f).2.2.1 x + (S.glue f').2.2.1 x; rw [b2, c2]; rfl
    · rw [a3]; show _ = (S.glue f).2.2.2.1 x + (S.glue f').2.2.2.1 x; rw [b3, c3]; rfl
    · rw [a4]; show _ = (S.glue f).2.2.2.2 x + (S.glue f').2.2.2.2 x; rw [b4, c4]; rfl
  map_smul' r f := by
    refine S.ext_eq_of_apply_eq (S.glue_mem _) (Submodule.smul_mem _ r (S.glue_mem f))
      fun x hx => ?_
    obtain ⟨b0, b1, b2, b3, b4⟩ := S.glue_apply f hx
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [(S.glue_apply _ hx).1]; show _ = r • (S.glue f).1 x; rw [b0]; rfl
    · rw [(S.glue_apply _ hx).2.1]; show _ = r • (S.glue f).2.1 x; rw [b1]; rfl
    · rw [(S.glue_apply _ hx).2.2.1]; show _ = r • (S.glue f).2.2.1 x; rw [b2]; rfl
    · rw [(S.glue_apply _ hx).2.2.2.1]; show _ = r • (S.glue f).2.2.2.1 x; rw [b3]; rfl
    · rw [(S.glue_apply _ hx).2.2.2.2]; show _ = r • (S.glue f).2.2.2.2 x; rw [b4]; rfl

/-- **The gluing map** `kerAPSMinus → extKernelMinus`. -/
def glueLin (S : IdElongation C g') : S.kerAPSMinus →ₗ[ℝ] C.extKernelMinus :=
  LinearMap.codRestrict C.extKernelMinus S.glueLinU S.glue_mem

theorem glueLin_injective (S : IdElongation C g') : Function.Injective S.glueLin := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro f hf
  have h0 : S.glue f = 0 := congrArg Subtype.val hf
  apply Subtype.ext
  refine S.eq_zero_of_apply_eq_zero_off f.2.1 f.2.2.1 fun x hx => ?_
  obtain ⟨e0, e1, e2, e3, e4⟩ := S.glue_apply f hx
  rw [h0] at e0 e1 e2 e3 e4
  exact ⟨e0.symm, e1.symm, e2.symm, e3.symm, e4.symm⟩

theorem glueLin_surjective (S : IdElongation C g') : Function.Surjective S.glueLin := by
  intro F
  let f : S.kerAPSMinus := ⟨S.revF F.2,
    S.revF_mem_minus F.2, S.revF_dirac F.2, S.revF_aps F.2⟩
  refine ⟨f, Subtype.ext ?_⟩
  refine S.ext_eq_of_apply_eq (S.glue_mem f) F.2 fun x hx => ?_
  obtain ⟨a0, a1, a2, a3, a4⟩ := S.glue_apply f hx
  obtain ⟨b0, b1, b2, b3, b4⟩ := S.revF_apply F.2 hx
  exact ⟨a0.trans b0, a1.trans b1, a2.trans b2, a3.trans b3, a4.trans b4⟩

/-- **K4 (`Ω⁻`)**: the K-side APS solutions are isomorphic to the extended `L²` kernel. -/
noncomputable def kerAPSMinusEquiv (S : IdElongation C g') :
    S.kerAPSMinus ≃ₗ[ℝ] C.extKernelMinus :=
  LinearEquiv.ofBijective S.glueLin ⟨S.glueLin_injective, S.glueLin_surjective⟩

theorem finrank_kerAPSMinus (S : IdElongation C g') :
    Module.finrank ℝ S.kerAPSMinus = Module.finrank ℝ C.extKernelMinus :=
  S.kerAPSMinusEquiv.finrank_eq

end IdElongation

end KSideSpace

end IndexTheory

end
