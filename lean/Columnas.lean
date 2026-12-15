import Inversos

/-!
# Una familia de palabras por cada producto de lenguajes

Las columnas se separan por una letra tres. El autómata global puede
reconocer una palabra de varias maneras. Basta extraer una de ellas.
-/
namespace Particion592.Verificador

abbrev Columnas := List AF
abbrev Partes := List Palabra

def junta : Partes → Palabra
  | [] => []
  | [w] => w
  | w::t::l => w++3::junta (t::l)

def Admite : Columnas → Partes → Prop
  | [],[] => True
  | a::l,w::t => Valida w ∧ acepta a w ∧ Admite l t
  | _,_ => False

def dominio : Columnas → Option AF
  | [] => none
  | [a] => some a
  | a::b::l => (dominio (b::l)).bind (concatenar a)

variable {a b : AF} {l s : Columnas} {t u : Partes} {w : Palabra}

theorem Admite.pegar (h : Admite l t) (e : Admite s u) : Admite (l++s) (t++u) := by
  induction l generalizing t with
  | nil => cases t <;> first | exact e | contradiction
  | cons a l ih =>
    cases t with
    | nil => contradiction
    | cons => exact ⟨h.1,h.2.1,ih h.2.2⟩

theorem Admite.misma (h : Admite l t) : l.length=t.length := by
  induction l generalizing t with
  | nil => cases t <;> first | rfl | contradiction
  | cons a l ih =>
    cases t with
    | nil => contradiction
    | cons => exact congrArg Nat.succ (ih h.2.2)

theorem junta_cons {w : Palabra} {t : Partes} (h : t≠[]) :
    junta (w::t)=w++3::junta t := by cases t <;> first | rfl | contradiction

theorem valida_corte {x y : Palabra} (v : Valida (x++3::y)) : Valida x ∧ Valida y :=
  ⟨fun _ h => v _ (List.mem_append_left _ h),fun _ h =>
    v _ (List.mem_append_right _ (List.mem_cons_of_mem _ h))⟩

theorem valida_pegar {x y : Palabra} (h : Valida x) (e : Valida y) :
    Valida (x++3::y) :=
  h.anexar (List.forall_mem_cons.mpr ⟨by unfold Letra;decide,e⟩)

theorem junta_valida (h : ∀ z ∈ t, Valida z) : Valida (junta t) := by
  induction t with
  | nil => simp [Valida,junta]
  | cons w t ih =>
    obtain ⟨w,h⟩ := List.forall_mem_cons.mp h
    cases t with
    | nil => exact w
    | cons => exact valida_pegar w (ih h)

theorem Admite.validas (h : Admite l t) : ∀ z ∈ t, Valida z := by
  induction l generalizing t with
  | nil => cases t <;> first | contradiction | simp
  | cons a l ih =>
    cases t with
    | nil => contradiction
    | cons => exact List.forall_mem_cons.mpr ⟨h.1,ih h.2.2⟩

theorem Admite.valida (h : Admite l t) : Valida (junta t) := junta_valida h.validas

theorem dominio_bien (e : dominio l=some a) (g : Valida w) (z : acepta a w) :
    ∃ t, Admite l t ∧ w=junta t := by
  induction l generalizing a w with
  | nil => contradiction
  | cons d l ih =>
    cases l with
    | nil =>
      rw [dominio] at e
      cases e
      exact ⟨[w],⟨g,z,trivial⟩,rfl⟩
    | cons b l =>
      rw [dominio] at e
      obtain ⟨u,r,s⟩ := Option.bind_eq_some_iff.mp e
      obtain ⟨x,y,rfl,v,k⟩ := concatenar_bien s g z
      obtain ⟨vx,vy⟩ := valida_corte g
      obtain ⟨t,f,rfl⟩ := ih r vy k
      have ne : t≠[] := fun eq => by subst t;exact f
      exact ⟨x::t,⟨vx,v,f⟩,(junta_cons ne).symm⟩

def girar (t : Partes) := t.reverse.map List.reverse

theorem junta_append (h : t≠[]) (e : u≠[]) : junta (t++u)=junta t++3::junta u := by
  induction t with
  | nil => contradiction
  | cons a l ih =>
    cases l with
    | nil => exact junta_cons e
    | cons b l =>
      rw [List.cons_append] at ih
      rw [List.cons_append,List.cons_append,junta,junta,ih (by simp)]
      simp

theorem junta_gira (t : Partes) : junta (girar t)=(junta t).reverse := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    by_cases e : t=[]
    · subst t; rfl
    have nz : girar t≠[] := by simp [girar,e]
    have h : girar (a::t)=girar t++[a.reverse] := by simp [girar]
    rw [h,junta_append nz (by simp),ih,junta_cons e]
    simp [junta]

def invertir : Columnas → Option Columnas
  | [] => some []
  | d::l => (inverso d).bind fun u => (invertir l).map fun t => t++[u]

theorem invertir_bien (e : invertir l=some s) (h : Admite l t) : Admite s (girar t) := by
  induction l generalizing s t with
  | nil =>
    rw [invertir] at e
    cases e
    cases t <;> first | contradiction | exact trivial
  | cons d l ih =>
    rw [invertir] at e
    obtain ⟨q,v,r⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨k,u,rfl⟩ := Option.map_eq_some_iff.mp r
    cases t with
    | nil => contradiction
    | cons w t =>
      have e : girar (w::t)=girar t++[w.reverse] := by simp [girar]
      rw [e]
      apply (ih u h.2.2).pegar
      refine ⟨h.1.girar,(inverso_bien v h.1.girar).mpr ?_,trivial⟩
      rw [List.reverse_reverse]
      exact h.2.1

end Particion592.Verificador
#print axioms Particion592.Verificador.dominio_bien
#print axioms Particion592.Verificador.invertir_bien
