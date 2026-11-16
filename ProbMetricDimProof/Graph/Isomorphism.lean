import ProbMetricDimProof.Graph.Automorphism
import ProbMetricDimProof.PDim.PolynomialFormula

/-! # Resolving families and profiles under graph isomorphisms -/

namespace ProbMetricDimProof

theorem ResolverSystem.resolving_equiv {V W X Y : Type*}
    [DecidableEq V] [DecidableEq W] (M : ResolverSystem V X) (N : ResolverSystem W Y)
    (e : V ≃ W) (f : X ≃ Y) (hd : ∀ s x, N.dist (e s) (f x) = M.dist s x)
    (S : Finset V) : M.Resolving S ↔ N.Resolving (S.map e.toEmbedding) := by
  constructor
  · intro h x y hxy
    obtain ⟨s, hs, hdist⟩ := h (f.symm x) (f.symm y)
      (fun heq => hxy (f.symm.injective heq))
    refine ⟨e s, Finset.mem_map.mpr ⟨s, hs, rfl⟩, ?_⟩
    simpa only [← hd, f.apply_symm_apply] using hdist
  · intro h x y hxy
    obtain ⟨s, hs, hdist⟩ := h (f x) (f y) (fun heq => hxy (f.injective heq))
    obtain ⟨v, hv, hvs⟩ := Finset.mem_map.mp hs
    change e v = s at hvs
    subst s
    refine ⟨v, hv, ?_⟩
    change N.dist (e v) (f x) ≠ N.dist (e v) (f y) at hdist
    simpa only [hd] using hdist

namespace Graph

open SimpleGraph

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
  [DecidableEq V] [DecidableEq W]

def mixedObjectEquiv (f : G ≃g H) : MixedObject G ≃ MixedObject H where
  toFun
    | .vertex v => .vertex (f v)
    | .edge e => .edge (f.mapEdgeSet e)
  invFun
    | .vertex v => .vertex (f.symm v)
    | .edge e => .edge (f.mapEdgeSet.symm e)
  left_inv x := by
    cases x with
    | vertex v => exact congrArg ResolverSystem.MixedObj.vertex (f.toEquiv.symm_apply_apply v)
    | edge e => exact congrArg ResolverSystem.MixedObj.edge (f.mapEdgeSet.symm_apply_apply e)
  right_inv x := by
    cases x with
    | vertex v => exact congrArg ResolverSystem.MixedObj.vertex (f.toEquiv.apply_symm_apply v)
    | edge e => exact congrArg ResolverSystem.MixedObj.edge (f.mapEdgeSet.apply_symm_apply e)

theorem vertex_resolving_iso (f : G ≃g H) (S : Finset V) :
    (vertexSystem G).Resolving S ↔ (vertexSystem H).Resolving (S.map f.toEquiv.toEmbedding) :=
  ResolverSystem.resolving_equiv _ _ f.toEquiv f.toEquiv (iso_dist f) S

theorem edge_resolving_iso (f : G ≃g H) (S : Finset V) :
    (edgeSystem G).Resolving S ↔ (edgeSystem H).Resolving (S.map f.toEquiv.toEmbedding) :=
  ResolverSystem.resolving_equiv _ _ f.toEquiv f.mapEdgeSet (iso_edgeDist f) S

theorem mixed_resolving_iso (f : G ≃g H) (S : Finset V) :
    MixedResolving G S ↔ MixedResolving H (S.map f.toEquiv.toEmbedding) := by
  apply ResolverSystem.resolving_equiv _ _ f.toEquiv (mixedObjectEquiv f) _ S
  intro s x
  cases x with
  | vertex v => exact iso_dist f s v
  | edge e => exact iso_edgeDist f s e

variable [Fintype V] [Fintype W]
attribute [local instance] Classical.propDecidable

theorem vertex_resolvingPolynomial_iso (f : G ≃g H) :
    resolvingPolynomial V (vertexSystem G).Resolving = resolvingPolynomial W (vertexSystem H).Resolving :=
  resolvingPolynomial_equiv f.toEquiv _ _ (vertex_resolving_iso f)

theorem edge_resolvingPolynomial_iso (f : G ≃g H) :
    resolvingPolynomial V (edgeSystem G).Resolving = resolvingPolynomial W (edgeSystem H).Resolving :=
  resolvingPolynomial_equiv f.toEquiv _ _ (edge_resolving_iso f)

theorem mixed_resolvingPolynomial_iso (f : G ≃g H) :
    mixedResolvingPolynomial G = mixedResolvingPolynomial H :=
  resolvingPolynomial_equiv f.toEquiv _ _ (mixed_resolving_iso f)

theorem vertex_nonResolvingCount_iso (f : G ≃g H) (k : Nat) :
    nonResolvingCount V (vertexSystem G).Resolving k =
      nonResolvingCount W (vertexSystem H).Resolving k := by
  have hp := resolvingPolynomial_equiv f.toEquiv
    (fun S => ¬ (vertexSystem G).Resolving S) (fun S => ¬ (vertexSystem H).Resolving S)
    (fun S => not_congr (vertex_resolving_iso f S))
  have hc := congrArg (fun P : Polynomial Int => P.coeff k) hp
  change (nonResolvingPolynomial V _).coeff k = (nonResolvingPolynomial W _).coeff k at hc
  simp only [coeff_nonResolvingPolynomial] at hc
  exact_mod_cast hc

theorem edge_nonResolvingCount_iso (f : G ≃g H) (k : Nat) :
    nonResolvingCount V (edgeSystem G).Resolving k =
      nonResolvingCount W (edgeSystem H).Resolving k := by
  have hp := resolvingPolynomial_equiv f.toEquiv
    (fun S => ¬ (edgeSystem G).Resolving S) (fun S => ¬ (edgeSystem H).Resolving S)
    (fun S => not_congr (edge_resolving_iso f S))
  have hc := congrArg (fun P : Polynomial Int => P.coeff k) hp
  change (nonResolvingPolynomial V _).coeff k = (nonResolvingPolynomial W _).coeff k at hc
  simp only [coeff_nonResolvingPolynomial] at hc
  exact_mod_cast hc

theorem mixed_nonResolvingCount_iso (f : G ≃g H) (k : Nat) :
    nonResolvingCount V (MixedResolving G) k = nonResolvingCount W (MixedResolving H) k := by
  have hp := resolvingPolynomial_equiv f.toEquiv
    (fun S => ¬ MixedResolving G S) (fun S => ¬ MixedResolving H S)
    (fun S => not_congr (mixed_resolving_iso f S))
  have hc := congrArg (fun P : Polynomial Int => P.coeff k) hp
  change (nonResolvingPolynomial V _).coeff k = (nonResolvingPolynomial W _).coeff k at hc
  simp only [coeff_nonResolvingPolynomial] at hc
  exact_mod_cast hc

theorem vertex_pdimClosedForm_iso (f : G ≃g H) :
    pdimClosedForm V (vertexSystem G).Resolving = pdimClosedForm W (vertexSystem H).Resolving := by
  rw [pdimClosedForm_eq_harmonic_sub_functional, pdimClosedForm_eq_harmonic_sub_functional,
    vertex_resolvingPolynomial_iso f, Fintype.card_congr f.toEquiv]

theorem edge_pdimClosedForm_iso (f : G ≃g H) :
    pdimClosedForm V (edgeSystem G).Resolving = pdimClosedForm W (edgeSystem H).Resolving := by
  rw [pdimClosedForm_eq_harmonic_sub_functional, pdimClosedForm_eq_harmonic_sub_functional,
    edge_resolvingPolynomial_iso f, Fintype.card_congr f.toEquiv]

theorem mixedPDimClosedForm_iso (f : G ≃g H) : mixedPDimClosedForm G = mixedPDimClosedForm H := by
  unfold mixedPDimClosedForm
  rw [pdimClosedForm_eq_harmonic_sub_functional, pdimClosedForm_eq_harmonic_sub_functional]
  change _ - couponPolynomialFunctional _ (mixedResolvingPolynomial G) =
    _ - couponPolynomialFunctional _ (mixedResolvingPolynomial H)
  rw [mixed_resolvingPolynomial_iso f, Fintype.card_congr f.toEquiv]

end Graph
end ProbMetricDimProof
