import Clausulas

/-!
# Tres palabras diferentes de una clase finita

Un perfil fija el orden de las fases y los cambios de turno. Las
longitudes concretas de los tramos no forman parte del perfil.
Con un perfil común se pueden combinar tres palabras independientes.
El resultado describe las tres proyecciones físicas y la cota de coste.
-/
namespace Particion592.Reflejo

abbrev Pal := List Nat

def costeTres (x y z : Pal) (s : Diario) :=
  (x.length+y.length+z.length+6) - (s.length-3)

def compatible (x y z : Pal) (D : Nat) :=
  ∃ s : Diario, cambios s ∧ Rango s ∧ vista 0 1 x s ∧
     vista 0 2 y s ∧ vista 1 2 z s ∧ costeTres x y z s ≤ D

variable {x y z : Pal} {D : Nat} {P : Perfil}

theorem combinar (h : P.valido) (b : P.numero ≤ D+3)
    (tx : acepta P x 0 1 .activo) (ty : acepta P y 0 2 .primero)
    (tz : acepta P z 1 2 .segundo) : compatible x y z D := by
  obtain ⟨t,i,a⟩ := tx
  obtain ⟨l,j,u⟩ := ty
  obtain ⟨k,r,v⟩ := tz
  have f := sincronizar h a u v
  have inicia : recibe false 0 t := by
    cases t with
    | nil => rfl
    | cons => exact .inr ⟨Nat.zero_le _,by simp⟩
  obtain ⟨s,w⟩ := f.juntar ⟨by decide,by decide,by decide⟩ inicia
  refine ⟨s,w.turnos,w.limites,w.activa.vista i.1 i.2,w.lado1.vista j.1 j.2,
    w.lado2.vista r.1 r.2,?_⟩
  have e := w.cuenta
  rw [i.largo,j.largo,r.largo] at e
  unfold costeTres
  omega

theorem compatible.invertir (h : compatible x y z D) (a : x.length%2=1)
    (b : y.length%2=1) (c : z.length%2=1) :
    compatible x.reverse y.reverse z.reverse D := by
  obtain ⟨s,t,r,i,j,k,l⟩ := h
  exact ⟨s.reverse,cambios_invertir t,fun _ u => r _ (List.mem_reverse.mp u),
    vista_invertir i a,vista_invertir j b,vista_invertir k c,
    by simpa only [costeTres,List.length_reverse] using l⟩

/-- La orientación es parte del dato que se fija. -/
abbrev Tipo := Perfil × Bool

def admite (D : Nat) (w : Pal) (t : Tipo) :=
  t.1.valido ∧ t.1.numero ≤ D+3 ∧ tres t.1 (if t.2 then w.reverse else w)

theorem fusion {t : Tipo} (ix : x.length%2=1) (iy : y.length%2=1) (iz : z.length%2=1)
    (a : admite D x t) (b : admite D y t) (c : admite D z t) : compatible x y z D := by
  obtain ⟨P,g⟩ := t
  cases g <;> simp only [admite,Bool.false_eq_true,↓reduceIte] at a b c
  · exact combinar a.1 a.2.1 a.2.2.1 b.2.2.2.1 c.2.2.2.2
  have q := combinar a.1 a.2.1 a.2.2.1 b.2.2.2.1 c.2.2.2.2
  simpa using q.invertir (by simpa using ix) (by simpa using iy) (by simpa using iz)

def topes : List Cota :=
  (List.range 5).flatMap fun a => (List.range 5).flatMap fun b =>
    (List.range 5).map fun c => fun i => if i=0 then a else if i=1 then b else c

theorem hay_tope (p : Cota) (h : ∀ i, 1 ≤ p i ∧ p i ≤ 4) : p ∈ topes := by
  refine List.mem_flatMap.mpr ⟨p 0,List.mem_range.mpr (Nat.lt_succ_of_le (h 0).2),?_⟩
  refine List.mem_flatMap.mpr ⟨p 1,List.mem_range.mpr (Nat.lt_succ_of_le (h 1).2),?_⟩
  refine List.mem_map.mpr ⟨p 2,List.mem_range.mpr (Nat.lt_succ_of_le (h 2).2),?_⟩
  funext i
  have e : i=0 ∨ i=1 ∨ i=2 := by
    simp only [Fin.ext_iff]
    change i.val=0 ∨ i.val=1 ∨ i.val=2
    omega
  rcases e with rfl|rfl|rfl <;> rfl

def perfiles : Nat → List Perfil
  | 0 => []
  | n+1 => .fin :: topes.flatMap fun p =>
    [false,true].flatMap fun b =>
      (perfiles n).flatMap fun f => [Perfil.izq p b f, Perfil.der p b f]

theorem hay_perfil (h : P.valido) (l : P.numero ≤ D) : P ∈ perfiles D := by
  induction P generalizing D with
  | fin =>
    cases D with
    | zero => simp [Perfil.numero] at l
    | succ => exact List.mem_cons_self
  | izq p b q ih =>
    cases D with
    | zero => simp [Perfil.numero] at l
    | succ D =>
      refine List.mem_cons.mpr (.inr (List.mem_flatMap.mpr ⟨p,hay_tope _ h.1,?_⟩))
      refine List.mem_flatMap.mpr ⟨b,by cases b <;> simp,?_⟩
      exact List.mem_flatMap.mpr ⟨q,ih h.2 (Nat.le_of_succ_le_succ l),List.mem_cons_self⟩
  | der p b q ih =>
    cases D with
    | zero => simp [Perfil.numero] at l
    | succ D =>
      refine List.mem_cons.mpr (.inr (List.mem_flatMap.mpr ⟨p,hay_tope _ h.1,?_⟩))
      refine List.mem_flatMap.mpr ⟨b,by cases b <;> simp,?_⟩
      exact List.mem_flatMap.mpr ⟨q,ih h.2 (Nat.le_of_succ_le_succ l),by simp⟩

def catalogo (D : Nat) : List Tipo :=
  (perfiles (D+3)).flatMap fun p => [(p,false),(p,true)]

theorem elegir_clase {W : Type} (u : W → Pal) (impar : ∀ i, (u i).length%2=1)
    (h : ∀ i, ∃ t, admite D (u i) t) :
    ∃ f : W → Tipo, (∀ i, f i ∈ catalogo D) ∧
    ∀ i j k, f i=f j → f i=f k → compatible (u i) (u j) (u k) D := by
  let f := fun i => (h i).choose
  have hf : ∀ i, admite D (u i) (f i) := fun i => (h i).choose_spec
  refine ⟨f,?_,?_⟩
  · intro i
    have s := hf i
    generalize f i = u at s ⊢
    obtain ⟨p,b⟩ := u
    refine List.mem_flatMap.mpr ⟨p,?_,by cases b <;> simp⟩
    exact hay_perfil s.1 s.2.1
  intro i j k ij ik
  exact fusion (impar _) (impar _) (impar _) (hf i) (ij.symm ▸ hf j) (ik.symm ▸ hf k)

end Particion592.Reflejo
#print axioms Particion592.Reflejo.elegir_clase

namespace Particion592.Certificados
open Particion592.Reflejo

theorem detecta {Z : Type} {palabra : Z → List Nat} {pred : Z → Nat → Prop}
    {D : Nat} {T : Tabla}
    (p : Traza (Permitida palabra pred D) T) (vacia : [] ∈ T)
    (z : Z) : ∃ t, admite D (palabra z) t := by
  apply Classical.byContradiction
  intro no
  have ok : modelo (pred z) T := by
    apply p.correcta
    intro c hc
    rcases hc with propia | ⟨P,bien,lim,regla⟩
    · exact propia z
    apply Classical.byContradiction
    intro malo
    rcases regla z (fun x hx e => malo ⟨x,hx,e⟩) with a|b
    · exact no ⟨(P,false),bien,lim,a⟩
    exact no ⟨(P,true),bien,lim,b⟩
  obtain ⟨x,hx,_⟩ := ok [] vacia
  contradiction

/-- Se admite una prueba directa o una refutación por producto de tramos.
El último caso permite que la cabecera se aplique al reflejo. -/
def Cubierta (D : Nat) (w : Pal) :=
  (∃ t, admite D w t) ∨
    ∃ (Z : Type) (u : Z → Pal) (p : Z → Nat → Prop) (T : Tabla) (z : Z),
      Traza (Permitida u p D) T ∧ [] ∈ T ∧ (w=u z ∨ w.reverse=u z)

theorem Cubierta.perfil {D : Nat} {w : Pal} (h : Cubierta D w) :
    ∃ t, admite D w t := by
  rcases h with u|⟨_,_,_,_,z,p,v,e⟩
  · exact u
  obtain ⟨⟨P,b⟩,q⟩ := detecta p v z
  rcases e with rfl|e
  · exact ⟨_,q⟩
  rw [← e] at q
  exact ⟨(P,!b),by cases b <;> simpa [admite] using q⟩

theorem clases_compatibles {D : Nat} {W : Type} (w : W → Pal)
    (impar : ∀ i, (w i).length%2=1) (h : ∀ i, Cubierta D (w i)) :
    ∃ f : W → Tipo, (∀ i, f i ∈ catalogo D) ∧
      ∀ i j k, f i=f j → f i=f k → compatible (w i) (w j) (w k) D :=
  elegir_clase w impar (fun i => (h i).perfil)

end Particion592.Certificados
#check Particion592.Certificados.clases_compatibles
#print axioms Particion592.Certificados.clases_compatibles
