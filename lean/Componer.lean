import Segmentos

/-!
# Concatenar casillas y añadir casillas vacías

Las dos listas de descripciones conservan sus huellas. Así se comprueba
la precedencia respecto de las señales que vienen después sin fijar las
multiplicidades de las casillas privadas.
-/
namespace Particion592.Interaccion.Arboles
open Reflejo

variable {G M : Type} {l t u v : List (Casilla G)} {D : G → Adorno M}
  {Z : G → Banda} {C : Compatible G} {a b i : Actor}
  {p q : Pista} {x y j k : List M} {f g : List G} {s r : Lista}

theorem permite_unir (h : f ∈ permite l) (e : g ∈ permite t) : f++g ∈ permite (l++t) := by
  induction l generalizing f with
  | nil =>
    have z : f=[] := h
    subst f; exact e
  | cons a l ih =>
    cases a with
    | none => exact ih h
    | some a =>
      obtain ⟨b,m⟩ := a
      cases b
      · obtain ⟨j,r,rfl⟩ := h
        exact ⟨_,ih r,rfl⟩
      obtain ⟨j,r,n,rfl⟩ := h
      exact ⟨_,ih r,n,List.append_assoc _ _ _⟩

theorem decora_unir (h : decora D f x s) (e : decora D g y r) :
    decora D (f++g) (x++y) (s++r) := by
  induction f generalizing x s with
  | nil =>
    obtain ⟨rfl,rfl⟩ := h
    exact e
  | cons a f ih =>
    cases x with
    | nil => contradiction
    | cons m x =>
      obtain ⟨u,p,v,q,rfl⟩ := h
      exact ⟨u,p,_,ih q,List.append_assoc _ _ _⟩

theorem lee_unir (h : lee D l x s) (e : lee D t y r) :
    lee D (l++t) (x++y) (s++r) := by
  obtain ⟨_,a,d⟩ := h
  obtain ⟨_,b,c⟩ := e
  exact ⟨_,permite_unir a b,decora_unir d c⟩

theorem region_unir (Z : G → Banda) (l t : List (Casilla G)) :
    region Z (l++t)=region Z l ∪ region Z t := by
  induction l with
  | nil => simp [region]
  | cons a l ih =>
    cases a with
    | none => exact ih
    | some a => simp only [List.cons_append,region,ih,Set.union_assoc]

theorem precede_union {A B C : Banda} (h : Precede A B) (e : Precede A C) :
    Precede A (B ∪ C) := fun s hs r q => q.elim (h s hs r) (e s hs r)

theorem precede_unir {A : Banda} (h : Precede A (region Z l)) (e : Precede A (region Z t)) :
    Precede A (region Z (l++t)) := by rw [region_unir];exact precede_union h e

theorem juntas_unir (h : Juntas Z C i a b l t) (e : Juntas Z C i a b u v)
    (f : Precede (region Z l) (region Z v)) (g : Precede (region Z t) (region Z u)) :
    Juntas Z C i a b (l++u) (t++v) := by
  induction h with
  | nil => exact e
  | saltar _ ih => exact .saltar (ih f g)
  | izq x p _ ih =>
    refine .izq x ?_ (ih (f.restringir Set.subset_union_right Set.Subset.rfl) g)
    exact precede_unir p (f.restringir Set.subset_union_left Set.Subset.rfl)
  | der x p _ ih =>
    refine .der x ?_ (ih f (g.restringir Set.subset_union_right Set.Subset.rfl))
    exact precede_unir p (g.restringir Set.subset_union_left Set.Subset.rfl)
  | ambos z p q _ ih =>
    refine .ambos z ?_ ?_ (ih (f.restringir Set.subset_union_right Set.Subset.rfl)
      (g.restringir Set.subset_union_right Set.Subset.rfl))
    · apply precede_unir p
      exact (f.restringir Set.subset_union_left Set.Subset.rfl)
    exact precede_unir q (g.restringir Set.subset_union_left Set.Subset.rfl)

structure Reune (D : G → Adorno M) (Z : G → Banda) (C : Compatible G)
    (i a b : Actor) (p : Pista) (x y : List M) (l t : List (Casilla G)) : Prop where
  juntas : Juntas Z C i a b l t
  primera : lee D l x (fotos a p)
  segunda : lee D t y (fotos b p)
  izq : region Z l ⊆ huella a p
  der : region Z t ⊆ huella b p

theorem Reune.unir (h : Reune D Z C i a b p x y l t) (e : Reune D Z C i a b q j k u v)
    (w : Anterior a b p q) : Reune D Z C i a b (p++q) (x++j) (y++k) (l++u) (t++v) where
  juntas := juntas_unir h.juntas e.juntas (w.estricto.restringir h.izq e.der)
    (w.girar.estricto.restringir h.der e.izq)
  primera := by rw [fotos_append];exact lee_unir h.primera e.primera
  segunda := by rw [fotos_append];exact lee_unir h.segunda e.segunda
  izq := by
    rw [region_unir]
    intro s m
    rw [huella,Set.mem_ofPred_eq,fotos_append,List.mem_append]
    exact m.imp (fun v => h.izq v) (fun v => e.izq v)
  der := by
    rw [region_unir]
    intro s m
    rw [huella,Set.mem_ofPred_eq,fotos_append,List.mem_append]
    exact m.imp (fun v => h.der v) (fun v => e.der v)

theorem Reune.cero : Reune D Z C i a b [] [] [] [] [] :=
  ⟨.nil,⟨[],rfl,rfl,rfl⟩,⟨[],rfl,rfl,rfl⟩,Set.empty_subset _,Set.empty_subset _⟩

theorem Reune.llena (n : ℕ) : Reune D Z C i a b [] [] []
    (List.replicate n none) (List.replicate n none) := by
  induction n with
  | zero => exact .cero
  | succ n ih =>
    rw [List.replicate_succ]
    exact ⟨.saltar ih.juntas,ih.primera,ih.segunda,ih.izq,ih.der⟩

theorem Reune.completar {n : ℕ} (h : Reune D Z C i a b p x y l t) (e : l.length≤n) :
    ∃ (v w : Pauta G n), Reune D Z C i a b p x y v.val w.val := by
  have ht := h.juntas.longitud
  let r := List.replicate (n-l.length) (none : Casilla G)
  have w := h.unir (Reune.llena (n-l.length)) (by intro _ _ _ z;contradiction)
  simp only [List.append_nil] at w
  exact ⟨⟨l++r,by simp [r];omega⟩,⟨t++r,by simp [r];omega⟩,w⟩

end Particion592.Interaccion.Arboles
#print axioms Particion592.Interaccion.Arboles.Reune.unir
