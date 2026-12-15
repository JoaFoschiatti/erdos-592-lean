import Reservar

/-!
# De la falta de una pareja favorable al conjunto rojo

Cada etapa debe atender una sola condición estable. El nodo nuevo es
posterior a todos los anteriores y acaba en una hoja o en un valor
completo. Si se agota el rango se termina inmediatamente el sufijo.
-/
noncomputable section
open Set Filter Ordinal
open scoped Ordinal
namespace Particion592.Interaccion
open Proceso Rangos

namespace Nodo
variable {X : Type} {G r : X → X → Prop} {f : X → ℕ} {a b : Ord}
  {S : Set X} {p q : Proceso X} {L : List (Nodo r f)} {u v : Nodo r f}

def nuevo (u : Nodo r f) (j : ℕ) := u.clase.getD j

theorem nueva_clase (u : Nodo r f) (j : ℕ) (x : X) (e : x ∈ u.bordes j) :
    f x=u.nuevo j := by
  unfold nuevo
  cases h : u.clase with
  | none => exact u.inicio h _ _ e
  | some k => exact u.nombre _ h _ (u.corte.contiene _ e)

def sigue (u v : Nodo r f) := v.grado<u.grado ∧ v.S ⊆ u.bordes v.fecha

def posterior (u v : Nodo r f) (L : List (Nodo r f)) (G : X → X → Prop) :=
  v.clase=some (u.nuevo v.fecha) ∧ (∀ z ∈ L, z.tiempo < v.tiempo) ∧ exige G L u v.llegada

theorem agregar (h : Legal G L) (a : posterior u v L G) : Legal G (v::L) := by
  obtain ⟨e,t,z⟩ := a
  refine ⟨?_,?_,?_⟩
  · intro w hw no
    rcases List.mem_cons.mp hw with rfl|q
    · rw [e] at no;contradiction
    exact h.1 w q no
  · intro x hx y hy eq
    rcases List.mem_cons.mp hx with rfl|q <;> rcases List.mem_cons.mp hy with rfl|p
    · rfl
    · exact ((t _ p).ne eq.symm).elim
    · exact ((t _ q).ne eq).elim
    exact h.2.1 _ q _ p eq
  intro x hx y hy lt ne
  rcases List.mem_cons.mp hx with rfl|q <;> rcases List.mem_cons.mp hy with rfl|p
  · exact (lt_irrefl _ lt).elim
  · exact (not_lt_of_ge (t _ p).le lt).elim
  · apply z ⟨x,q⟩
    cases g : u.clase with
    | none => exact .inl rfl
    | some k =>
      rw [e,nuevo,g] at ne
      exact .inr ne
  exact h.2.2 _ q _ p lt ne

theorem creciente (L : List (Nodo r f)) : ∃ m, 0<m ∧ ∀ t ∈ L, t.tiempo < m := by
  induction L with
  | nil => exact ⟨1,by decide,by simp⟩
  | cons x l ih =>
    obtain ⟨m,b,k⟩ := ih
    refine ⟨x.tiempo+m,by omega,?_⟩
    intro t ht
    rcases List.mem_cons.mp ht with rfl|h
    · omega
    exact (k t h).trans_le (Nat.le_add_left _ _)

private theorem montar_nodo {j : ℕ} {c : Ord} (d : c<u.grado)
    (h : Rico r (u.bordes j) c q) (e : exige G L u (opcion q)) :
    ∃ v, posterior u v L G ∧ sigue u v ∧ v.fecha=j ∧ v.grado=c := by
  obtain ⟨m,hm,may⟩ := creciente L
  rcases eq_or_ne c 0 with rfl|nz
  · have z := estable G L u
    obtain ⟨w,hw,k⟩ := h.completa rfl _ z (z.seguir e)
    obtain ⟨B,t⟩ := (Rico.dar (r:=r) (S:={w}) (v:=w) rfl).tramos
    let v : Nodo r f := {
      tiempo := m, fecha := j, clase := some (u.nuevo j)
      sin_clase := by simp [hm.ne']
      S := {w}, grado := 0, obra := da w, bordes := B, corte := t
      inicio := fun no => by contradiction
      nombre := by
        intro i eq x hx
        cases eq
        rw [Set.mem_singleton_iff] at hx
        exact hx.symm ▸ nueva_clase u j w hw
      llegada := da w, espera := .cerrada [] w
      positivo := fun h => (lt_irrefl _ h).elim
      final := fun _ => ⟨w,rfl,rfl,rfl⟩ }
    exact ⟨v,⟨rfl,may,k⟩,⟨d,singleton_subset_iff.mpr hw⟩,rfl,rfl⟩
  obtain ⟨B,t⟩ := h.tramos
  let v : Nodo r f := {
    tiempo := m, fecha := j, clase := some (u.nuevo j)
    sin_clase := by simp [hm.ne']
    S := u.bordes j, grado := c, obra := q, bordes := B, corte := t
    inicio := fun no => by contradiction
    nombre := fun i eq => by cases eq;exact nueva_clase u j
    llegada := opcion q, espera := .abierta [] q
    positivo := fun _ => ⟨rfl,rfl⟩
    final := fun h => (nz h).elim }
  exact ⟨v,⟨rfl,may,e⟩,⟨d,Subset.rfl⟩,rfl,rfl⟩

theorem avanzar (s : ∀ {x y}, G x y → G y x) (leg : Legal G L)
    (hu : u ∈ L) (lt : b < u.grado) (N : ℕ) :
    ∃ v, Legal G (v::L) ∧ sigue u v ∧ b≤v.grado ∧ N<v.fecha := by
  have e := proteger s leg hu (zero_le.trans_lt lt)
  obtain ⟨j,t,c,le,d,q,pq,g⟩ := u.corte.avanza b lt N _ (estable G L u) e
  obtain ⟨v,ant,a,eq1,eq2⟩ := montar_nodo d g pq
  exact ⟨v,agregar leg ant,a,eq2.symm ▸ le,eq1.symm ▸ t⟩

theorem color_fin (s : ∀ {x y}, G x y → G y x) (leg : Legal G L)
    (hu : u ∈ L) (hv : v ∈ L) (g : u.grado=0) (j : v.grado=0)
    {x y : X} (hx : x ∈ u.S) (hy : y ∈ v.S) (d : u.tiempo<v.tiempo)
    (e : u.clase≠v.clase) : ¬G x y := by
  obtain ⟨z,a,_,k⟩ := u.final g
  obtain ⟨t,b,l,_⟩ := v.final j
  rw [a,mem_singleton_iff] at hx
  rw [b,mem_singleton_iff] at hy
  subst x y
  have w := leg.2.2 _ hu _ hv d e
  rw [k,l] at w
  intro azul
  exact w (by simpa only [Vence,eval,salida,color] using s azul)

def familia (s : ∀ {x y}, G x y → G y x)
    (n : ∀ x y, r x y → f x=f y → ¬G x y) (h : Numerado r S a p f) (t : 0<a)
    (e : ¬Duelo (color G) p p) : Familia (Nodo r f) X r (fun x y => ¬G x y) where
  raiz := origen h t
  grado := Nodo.grado
  fecha := Nodo.fecha
  dominio := Nodo.S
  hijo := sigue
  legal := Legal G
  inicial := legal_origen h t e
  baja _ _ u := u.1
  contiene u _ a := a.2.trans (u.corte.contiene _)
  orden u _ _ b c lt := fun _ hx _ hy => u.corte.orden _ _ lt _ (b.2 hx) _ (c.2 hy)
  ampliar _ l _ k _ lt := avanzar s l k lt
  completo _ _ u _ a := by
    obtain ⟨v,q,_⟩ := u.final a
    exact ⟨v,q.symm ▸ rfl⟩
  homogeneo := by
    intro L k u hu gu v hv gv x hx y hy rel
    by_cases same : u.clase=v.clase
    · apply n x y rel
      cases w : v.clase with
      | none =>
        have eq := k.2.1 u hu v hv ((u.sin_clase.mp (same.trans w)).trans
          (v.sin_clase.mp w).symm)
        subst v
        obtain ⟨a,q,_⟩ := u.final gu
        rw [q,mem_singleton_iff] at hx hy
        rw [hx,hy]
      | some m => exact (u.nombre m (same.trans w) x hx).trans (v.nombre m w y hy).symm
    rcases lt_trichotomy u.tiempo v.tiempo with lt|eq|lt
    · exact color_fin s k hu hv gu gv hx hy lt same
    · exact (same (congrArg clase (k.2.1 _ hu _ hv eq))).elim
    exact fun g => color_fin s k hv hu gv gu hy hx lt (Ne.symm same) (s g)

theorem falta_azul (s : ∀ {x y}, G x y → G y x)
    (n : ∀ x y, r x y → f x=f y → ¬G x y) (h : Numerado r S a p f) (t : 0<a)
    (num : ∃ d : ℕ → Ord, ∀ i < a, ∃ n, d n=i) (e : ¬Duelo (color G) p p) :
    ∃ R : Set X, Alta r a R ∧ ∀ x ∈ R, ∀ y ∈ R, r x y → ¬G x y := by
  obtain ⟨d,k⟩ := num
  obtain ⟨R,_,z,l⟩ := (familia s n h t e).familia_roja d k
  exact ⟨R,z,l⟩

end Nodo
end Particion592.Interaccion
#print axioms Particion592.Interaccion.Nodo.falta_azul
