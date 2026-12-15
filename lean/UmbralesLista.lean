import Recursos
import Numeracion

/-!
# Los intervalos físicos de una operación épsilon

Tras el prefijo actual, una respuesta puede omitir varios hijos.
Su primer número nuevo ordena los intervalos. Fijada la respuesta hasta
la entrada elegida, el hijo seleccionado ordena las continuaciones.
-/
noncomputable section
open Set Filter Ordinal
namespace Particion592.Interaccion
open Proceso Proyecciones Rangos

variable {A Y : Type} {μ : Ultrafilter A} {e a b : Ord}
  {D : Modelos.Escalera e} {n m j : ℕ}
  {r : A → A → Prop} {s : Y → Y → Prop}

abbrev Texto (A : Type) := List (ℕ × A)
abbrev Bosque (D : Modelos.Escalera e) (A : Type) := arbolListas (B:=A) e D.cofinal

def tras (p : Texto A) (w : D.Lista A) := ∃ t, w.val=p++t
def empieza (p : Texto A) (m : ℕ) (w : D.Lista A) := ∃ v t, w.val=p++(m,v)::t
def bloque (V : Set (D.Lista A)) (d : D.Lista A → Set Y) (p : Texto A) (m : ℕ) :=
  {y | ∃ w ∈ V, empieza p m w ∧ y ∈ d w}
def resto (V : Set (D.Lista A)) (d : D.Lista A → Set Y) (p : Texto A) :=
  {y | ∃ w ∈ V, tras p w ∧ y ∈ d w}

def Cono (p : Texto A) (x : Estado (Bosque D A) μ n) :=
  x.toFilter ≤ Filter.comap lugar (cono D.f e p)

variable {S : Set Y} {V : Set (D.Lista A)} {d : D.Lista A → Set Y}
  {k : D.Lista A → Proceso Y} {p : Texto A} {x : Estado (Bosque D A) μ n}

theorem lex_texto {r : A → A → Prop} {l t : List A} (u : List A) (h : List.Lex r l t) :
    List.Lex r (u++l) (u++t) := by
  induction u with
  | nil => exact h
  | cons _ _ ih => exact .cons ih

theorem por_numero {v w : D.Lista A} (h : empieza p j v) (g : empieza p m w)
    (u : j<m) : D.compara r v w := by
  obtain ⟨_,_,e⟩ := h
  obtain ⟨_,_,t⟩ := g
  unfold Modelos.Escalera.compara
  rw [e,t]
  exact lex_texto p (.rel (.inl u))

theorem por_hijo {z : Sitio A D.f e} {v w : D.Lista A} {i l : A}
    (h : tras (agregar z i) v) (g : tras (agregar z l) w)
    (u : r i l) : D.compara r v w := by
  obtain ⟨_,e⟩ := h
  obtain ⟨_,t⟩ := g
  unfold Modelos.Escalera.compara
  rw [e,t,agregar,agregar,List.append_assoc,List.append_assoc]
  exact lex_texto _ (.rel (.inr ⟨rfl,u⟩))

theorem por_entrada {z : Sitio A D.f e} (h : z ∈ cerca D.f e p j) :
    ∃ m>j, ∀ v, ∀ w : D.Lista A, tras (agregar z v) w → empieza p m w := by
  rcases h with ⟨eq,gt⟩|⟨m,u,t,gt,eq⟩
  · refine ⟨_,gt,?_⟩
    rintro v w ⟨l,e⟩
    exact ⟨v,l,by rw [e,agregar,eq,List.append_assoc]; rfl⟩
  refine ⟨_,gt,?_⟩
  rintro v w ⟨l,e⟩
  refine ⟨u,t++[(z.val.2,v)]++l,?_⟩
  rw [e,agregar,eq]
  simp

theorem Marco.por_bloques (g : Marco (D.compara r) s S d V b k) (p : Texto A) :
    Divide s S (bloque V d p) where
  contiene := by
    rintro _ y ⟨v,hv,_,u⟩
    exact g.cabe _ hv u
  orden := by
    rintro i j lt x ⟨v,hv,iv,u⟩ y ⟨w,hw,jw,t⟩
    exact g.orden _ hv _ hw (por_numero iv jw lt) _ u _ t

theorem Marco.por_restos (g : Marco (D.compara r) s S d V b k) (z : Sitio A D.f e)
    {v w : A} (u : r v w) :
    Antes s (resto V d (agregar z v)) (resto V d (agregar z w)) := by
  rintro x ⟨l,hl,h,u1⟩ y ⟨t,ht,e,u2⟩
  exact g.orden _ hl _ ht (por_hijo h e u) _ u1 _ u2

theorem dentro {z : Sitio A D.f e}
    (h : ∀ v, ∀ w : D.Lista A, tras (agregar z v) w → empieza p m w) (v : A) :
    resto V d (agregar z v) ⊆ bloque V d p m := by
  rintro x ⟨w,hw,t,hx⟩
  exact ⟨w,hw,h _ _ t,hx⟩

variable [Nonempty A]

omit [Nonempty A] in
theorem Cono.umbral (h : Cono p x) (N : ℕ) :
    ∀ᶠ y : X (Bosque D A) μ n in x, lugar y ∈ cerca D.f e p N :=
  (map_le_iff_le_comap.mpr h) ⟨N,Subset.rfl⟩

theorem Cono.grande (h : Cono p x) (N : ℕ) :
    ∀ᶠ w : D.Lista A in terminado (Cierre.para_listas D) x,
      ∃ m>N, empieza p m w := by
  apply Ultrafilter.mem_map.mpr
  filter_upwards [h.umbral N] with y hy
  obtain ⟨m,v,t,gt,u⟩ := D.supera p N _ hy
  exact ⟨m,gt,v,t,u⟩

theorem Cono.posterior (h : Cono p x) :
    ∀ᶠ w : D.Lista A in terminado (Cierre.para_listas D) x, tras p w := by
  filter_upwards [h.grande 0] with w hw
  obtain ⟨m,_,v,t,eq⟩ := hw
  exact ⟨(m,v)::t,eq⟩

theorem libre_lista (r : A → A → Prop) (h : Cono [] x) :
    Libre (terminado (Cierre.para_listas D) x) (D.compara r)
      (fun w => Modelos.Escalera.cabecera w.val) := by
  constructor
  · intro n
    filter_upwards [h.grande n] with w hw
    obtain ⟨m,gt,v,t,eq⟩ := hw
    rwa [eq,List.nil_append,Modelos.Escalera.cabecera]
  intro v w
  unfold Modelos.Escalera.compara
  dsimp only
  cases v.val <;> cases w.val <;> simp only [Modelos.Escalera.cabecera]
  · intro e;exact (lt_irrefl _ e).elim
  · exact fun _ => .nil
  · exact fun t => (not_lt_zero t).elim
  exact fun t => .rel (.inl t)

end Particion592.Interaccion
#print axioms Particion592.Interaccion.libre_lista
