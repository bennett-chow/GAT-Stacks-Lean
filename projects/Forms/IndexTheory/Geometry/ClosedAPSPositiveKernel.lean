import IndexTheory.Geometry.ClosedAPSInteriorDirac
import IndexTheory.Geometry.ClosedSignatureGraphChirality
import IndexTheory.Geometry.ClosedAPSOppositeModes
import IndexTheory.Geometry.SignatureTuplePullback

/-! # Geometric APS solutions from the actual closed graph -/
noncomputable section
open Classical Set Bundle Manifold DifferentialGeometry TopologicalSpace Filter
open scoped Manifold ContDiff Topology BoundedContinuousFunction
namespace IndexTheory.Collar
variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [SigmaCompactSpace M]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y)
  (W : Whitney.Data (EuclideanSpace ℝ (Fin 4)) M)
  (K : Set M) [CompactSpace K]
  (g : SmoothRiemannianMetric (𝓡 4) M) (o : ManifoldOrientation (𝓡 4) M 4)
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)
  (c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) (Y × ℝ) M ∞)
  {ε : ℝ} (hε : 0 < ε) (hsrc : univ ×ˢ Ioo (-ε) ε ⊆ c.source)
  (hside : ∀ y t, t ∈ Ioo (-ε) ε → (c (y,t) ∈ K ↔ t ≤ 0))
  (hfr : frontier K ⊆ c '' (univ ×ˢ Ioo (-ε) ε))
  (χ : C^∞⟮((𝓡 3).prod 𝓘(ℝ)), Y × ℝ; 𝓘(ℝ), ℝ⟯)
  (hχ : tsupport χ ⊆ c.source)
  {V : Set (Y × ℝ)} (hc : IsometricNeckOn c h oY g o V) (hχV : tsupport χ ⊆ V)
  {B : Set (Y × ℝ)} (hB : IsOpen B) (hboundary : ∀ y, (y,0) ∈ B)
  (hχB : ∀ p ∈ B, χ p = 1)
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) N]
  [IsManifold (𝓡 4) ∞ N]
local notation "FormsN" => DifferentialForm (𝓡 4) N 0 × DifferentialForm (𝓡 4) N 1 ×
  DifferentialForm (𝓡 4) N 2 × DifferentialForm (𝓡 4) N 3 × DifferentialForm (𝓡 4) N 4
variable (gN : SmoothRiemannianMetric (𝓡 4) N) (oN : ManifoldOrientation (𝓡 4) N 4)
  (F : N ≃ₘ⟮𝓡 4,𝓡 4⟯ (TopologicalSpace.Opens.mk (_root_.interior K) isOpen_interior : Opens M))
  (hFi : ∀ x v w, (g.restrictOpen (TopologicalSpace.Opens.mk (_root_.interior K) isOpen_interior : Opens M)).inner (F x)
    (mfderiv (𝓡 4) (𝓡 4) F x v) (mfderiv (𝓡 4) (𝓡 4) F x w) = gN.inner x v w)
  (hFo : ∀ x, Orientation.map (Fin 4)
    ((F.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
    (oN.orientation x) = (o.restrictOpen (TopologicalSpace.Opens.mk (_root_.interior K) isOpen_interior : Opens M)).orientation (F x))
  {U : Type} [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U]
  [IsManifold (𝓡 4) ∞ U]
  {ĝ : SmoothRiemannianMetric (𝓡 4) U} {oU : ManifoldOrientation (𝓡 4) U 4}
  {E : CylindricalEnd U Y ĝ oU h oY.opposite} (S : IsoElongation E gN oN.opposite)
  (hSε : S.ε = ε) (hSc : ∀ q ∈ univ ×ˢ Ioo (-ε) 0, (F (S.c q) : M) = c q)

include WY hε hsrc hside hfr hc hχV hB hboundary hχB hFi hFo hSε hSc in
/-- The positive zero graph produces a positive Dirac solution satisfying the complete
nonpositive cut on the reversed neck. The original section fixes all five values. -/
theorem exists_apsPlusSolution_of_mem_closedGraph
    (u : K →ᵇ Whitney.FormFibre4 W.n)
    (hu : (u,0) ∈ (apsPlusCore W K g o h oY c χ hχ).topologicalClosure) :
    ∃ f : FormsN, f ∈ (signatureComplex4 gN oN).plus ∧
      (signatureComplex4 gN oN).dirac f = 0 ∧ (∀ i : evenSigIdx h oY.opposite,
        evenSigEigenvalue h oY.opposite i ≤ 0 →
        Tendsto (S.nE f i) (𝓝[<] 0) (𝓝 0) ∧ Tendsto (S.nO f i) (𝓝[<] 0) (𝓝 0)) ∧
      ∀ x : N, let L := mfderiv (𝓡 4) (𝓡 4) F x
        let a := u ⟨F x,interior_subset (F x).property⟩
        f.1 x = (W.ρ 0 (F x : M) (Whitney.FormFibre4.pr₀ a)).compContinuousLinearMap L ∧
        f.2.1 x = (W.ρ 1 (F x : M) (Whitney.FormFibre4.pr₁ a)).compContinuousLinearMap L ∧
        f.2.2.1 x = (W.ρ 2 (F x : M) (Whitney.FormFibre4.pr₂ a)).compContinuousLinearMap L ∧
        f.2.2.2.1 x = (W.ρ 3 (F x : M) (Whitney.FormFibre4.pr₃ a)).compContinuousLinearMap L ∧
        f.2.2.2.2 x = (W.ρ 4 (F x : M) (fibrePr₄ a)).compContinuousLinearMap L := by
  obtain ⟨Φ,hDΦ,hΦ⟩ := exists_diracSolutionOnInterior_of_mem_apsGraphClosure W K g o h oY c
    hε hsrc hside hfr χ hχ hc hχV hB hboundary hχB u (Or.inl hu)
  have hplus := mem_plus_of_mem_squaredSignatureGraphClosure W K g o
    ((signatureComplex4 g o).plus ⊓ apsSquaredDomain h oY c χ hχ (Ici 0))
    inf_le_left hu (TopologicalSpace.Opens.mk (_root_.interior K) isOpen_interior : Opens M) interior_subset Φ hΦ
  let f := pullbackT F F.contMDiff Φ
  have hf : f ∈ (signatureComplex4 gN oN).plus := by
    rw [StarComplex4.Data.mem_plus]
    change (signatureComplex4 gN oN).tau (pullbackT F F.contMDiff Φ) = _
    rw [tau_pullbackT gN (g.restrictOpen (TopologicalSpace.Opens.mk (_root_.interior K) isOpen_interior : Opens M)) oN (o.restrictOpen (TopologicalSpace.Opens.mk (_root_.interior K) isOpen_interior : Opens M)) F F.isLocalDiffeomorph hFi hFo,
      (signatureComplex4 (g.restrictOpen (TopologicalSpace.Opens.mk (_root_.interior K) isOpen_interior : Opens M)) (o.restrictOpen (TopologicalSpace.Opens.mk (_root_.interior K) isOpen_interior : Opens M))).mem_plus.mp hplus]
  have hDf : (signatureComplex4 gN oN).dirac f = 0 := by
    change (signatureComplex4 gN oN).dirac (pullbackT F F.contMDiff Φ) = 0
    rw [dirac_pullbackT gN (g.restrictOpen (TopologicalSpace.Opens.mk (_root_.interior K) isOpen_interior : Opens M)) oN (o.restrictOpen (TopologicalSpace.Opens.mk (_root_.interior K) isOpen_interior : Opens M)) F F.isLocalDiffeomorph hFi hFo,hDΦ]
    exact map_zero (pullbackTLinearEquiv F)
  have hfval (x : N) :
      f.1 x = (W.ρ 0 (F x : M) (Whitney.FormFibre4.pr₀ (u ⟨F x,interior_subset (F x).property⟩))).compContinuousLinearMap
        (mfderiv (𝓡 4) (𝓡 4) F x) ∧
      f.2.1 x = (W.ρ 1 (F x : M) (Whitney.FormFibre4.pr₁ (u ⟨F x,interior_subset (F x).property⟩))).compContinuousLinearMap
        (mfderiv (𝓡 4) (𝓡 4) F x) ∧
      f.2.2.1 x = (W.ρ 2 (F x : M) (Whitney.FormFibre4.pr₂ (u ⟨F x,interior_subset (F x).property⟩))).compContinuousLinearMap
        (mfderiv (𝓡 4) (𝓡 4) F x) ∧
      f.2.2.2.1 x = (W.ρ 3 (F x : M) (Whitney.FormFibre4.pr₃ (u ⟨F x,interior_subset (F x).property⟩))).compContinuousLinearMap
        (mfderiv (𝓡 4) (𝓡 4) F x) ∧
      f.2.2.2.2 x = (W.ρ 4 (F x : M) (fibrePr₄ (u ⟨F x,interior_subset (F x).property⟩))).compContinuousLinearMap
        (mfderiv (𝓡 4) (𝓡 4) F x) := by
    obtain ⟨h0,h1,h2,h3,h4⟩ := hΦ (F x)
    simp only [f,pullbackT,DifferentialForm.pullback_apply,h0,h1,h2,h3,h4]
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  refine ⟨f,hf,hDf,?_,hfval⟩
  let φ : N → M := fun x => F x
  have hφ : ContMDiff (𝓡 4) (𝓡 4) ∞ φ := contMDiff_subtype_val.comp F.contMDiff
  let uM : M → Whitney.FormFibre4 W.n := fun x => if hx : x ∈ K then u ⟨x,hx⟩ else 0
  have huM : ContinuousOn uM K := by
    rw [continuousOn_iff_continuous_domRestrict]
    have he : K.domRestrict uM = u := by funext x; exact dite_eq_left x.property
    rw [he]
    exact u.continuous
  have hs (y : Y) (t : ℝ) (ht : t ∈ Icc (-S.ε/2) 0) : (y,t) ∈ c.source :=
    hsrc ⟨mem_univ y,by constructor <;> linarith [S.ε_pos,ht.1,ht.2]⟩
  have hKc (y : Y) (t : ℝ) (ht : t ∈ Icc (-S.ε/2) 0) : c (y,t) ∈ K :=
    (hside y t (by constructor <;> linarith [S.ε_pos,ht.1,ht.2])).mpr ht.2
  intro i hi
  apply S.tendsto_zero_nonpositiveModes_of_plusCoreClosure WY W φ hφ c g o χ hχ
    (fun y => hχB _ (hboundary y)) uM huM u (fun x => dite_eq_left x.property) hs hKc
    (fun q hq => hSc q (by simpa only [hSε] using hq)) f ?_ hu i hi
  intro q hq
  have hq' : q ∈ univ ×ˢ Ioo (-ε) 0 := by simpa only [hSε] using hq
  have hcq := hSc q hq'
  have hk : c q ∈ K := hcq ▸ interior_subset (F (S.c q)).property
  have hd : mfderiv (𝓡 4) (𝓡 4) φ (S.c q) = mfderiv (𝓡 4) (𝓡 4) F (S.c q) :=
    DifferentialGeometry.Topology.mfderiv_subtypeVal_comp (TopologicalSpace.Opens.mk (_root_.interior K) isOpen_interior : Opens M) F (S.c q)
  dsimp only
  rw [hd]
  have hv := hfval (S.c q)
  have hv4 := And.intro hv.1 (And.intro hv.2.1 (And.intro hv.2.2.1 hv.2.2.2.1))
  simpa only [uM,dite_eq_left hk,hcq] using hv4

end IndexTheory.Collar
end
