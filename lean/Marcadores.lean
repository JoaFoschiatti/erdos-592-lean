import Transferir

/-!
# Alturas físicas y alturas visibles

Una altura se asigna a cada marca física. Si una vista no la observa,
su altura se incorpora al máximo que se leerá en la próxima visible.
La altura de la primera marca de un subárbol no interviene en sus
separaciones interiores.
-/
namespace Particion592.Interaccion.Arboles
open Reflejo

abbrev Punto := Nat × Senal
abbrev Pista := List Punto

def subirDato (h : Nat) : List Nat → List Nat
  | [] => []
  | x::s => max h x::s

def fija (h : Nat) : List Nat → List Nat
  | [] => []
  | _::s => h::s

def alturas (a : Actor) : Pista → List Nat
  | [] => []
  | (h,s)::l => if s.evento.cede a then h::alturas a l else subirDato h (alturas a l)

def fotos (a : Actor) (l : Pista) := (l.map Prod.snd).filter (fun s => s.evento.cede a)

def Limite (d : Nat) (l : Pista) := ∀ z ∈ l, z.1≤d
def Abre (d : Nat) : Pista → Prop
  | [] => True
  | z::_ => z.1=d
def Interno (d : Nat) (l : Pista) := ∀ z ∈ l.tail, z.1<d
def Menores (d : Nat) (l : List Nat) := ∀ h ∈ l, h<d

variable {a b : Actor} {d h k : Nat} {l r : Pista} {s : Senal} {u v : List Nat}

theorem fotos_append (a : Actor) (l r : Pista) : fotos a (l++r) = fotos a l ++ fotos a r :=
  by simp [fotos]

theorem fotos_mem : s ∈ fotos a l ↔ (∃ h, (h,s) ∈ l) ∧ s.evento.cede a=true := by
  simp only [fotos,List.mem_filter,List.mem_map]
  constructor
  · rintro ⟨⟨⟨h,s⟩,t,rfl⟩,ok⟩
    exact ⟨⟨_,t⟩,ok⟩
  rintro ⟨⟨h,t⟩,ok⟩
  exact ⟨⟨_,t,rfl⟩,ok⟩

@[simp] theorem largo_subir (h : Nat) (l : List Nat) :
    (subirDato h l).length=l.length := by cases l <;> rfl

@[simp] theorem largo_fija (h : Nat) (l : List Nat) : (fija h l).length=l.length := by
  cases l <;> rfl

@[simp] theorem fija_sube (d h : Nat) (l : List Nat) :
    fija d (subirDato h l)=fija d l := by cases l <;> rfl

@[simp] theorem fija_fija (d h : Nat) (l : List Nat) :
    fija d (fija h l)=fija d l := by cases l <;> rfl

@[simp] theorem fija_vacia : fija d u=[] ↔ u=[] := by cases u <;> simp [fija]

theorem largo_fotos (a : Actor) (l : Pista) : (fotos a l).length=(alturas a l).length := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    obtain ⟨h,s⟩ := z
    cases e : s.evento.cede a <;> simp [fotos,alturas,e] at ih ⊢ <;> exact ih

theorem fotos_vacias : fotos a l=[] ↔ alturas a l=[] := by
  rw [← List.length_eq_zero_iff,largo_fotos,List.length_eq_zero_iff]

theorem Limite.altura (a : Actor) (m : Limite d l) : ∀ h ∈ alturas a l, h≤d := by
  induction l with
  | nil => simp [alturas]
  | cons z l ih =>
    obtain ⟨k,s⟩ := z
    have p : k≤d := m _ List.mem_cons_self
    have q := ih fun t ht => m t (List.mem_cons_of_mem _ ht)
    rw [alturas]
    split
    · exact List.forall_mem_cons.mpr ⟨p,q⟩
    generalize alturas a l = v at q ⊢
    cases v with
    | nil => simp [subirDato]
    | cons x v =>
      obtain ⟨u,w⟩ := List.forall_mem_cons.mp q
      exact List.forall_mem_cons.mpr ⟨max_le p u,w⟩

theorem empieza_d (a : Actor) (m : Limite d l) (h : Abre d l) :
    fija d (alturas a l)=alturas a l := by
  cases l with
  | nil => rfl
  | cons z l =>
    obtain ⟨k,s⟩ := z
    change k=d at h
    subst k
    rw [alturas]
    split
    · rfl
    have e := Limite.altura a (l:=l) (d:=d) (fun t ht => m t (List.mem_cons_of_mem _ ht))
    generalize alturas a l = v at e ⊢
    cases v with
    | nil => rfl
    | cons k v =>
      have t := e _ List.mem_cons_self
      simp [fija,subirDato,max_eq_left t]

theorem subir_append (le : h≤d) (e : fija d v=v) (u : List Nat) :
    subirDato h (u++v)=subirDato h u ++ v := by
  cases u with
  | cons => rfl
  | nil =>
    cases v with
    | nil => rfl
    | cons k v =>
      have eq : d=k := (List.cons.inj e).1
      subst k
      simp [subirDato,max_eq_right le]

theorem alturas_append (m : Limite d l) (q : fija d (alturas a r)=alturas a r) :
    alturas a (l++r)=alturas a l ++ alturas a r := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    obtain ⟨h,s⟩ := z
    have u := ih fun t ht => m t (List.mem_cons_of_mem _ ht)
    rw [List.cons_append,alturas,alturas,u]
    split
    · rfl
    exact subir_append (m _ List.mem_cons_self) q _

theorem fija_append (q : fija d v=v) (u : List Nat) :
    fija d (u++v) = fija d u ++ v := by
  cases u with
  | nil => exact q
  | cons => rfl

theorem separar (p : Limite d l.tail) (q : Limite d r) (e : Abre d r) :
    fija d (alturas a (l++r))=fija d (alturas a l) ++ fija d (alturas a r) := by
  have f := empieza_d a q e
  rw [f]
  cases l with
  | nil => exact f
  | cons z l =>
    obtain ⟨h,s⟩ := z
    rw [List.cons_append,alturas,alturas,alturas_append (l:=l) p f]
    split
    · rfl
    simp only [fija_sube,fija_append f]

theorem internos (a : Actor) (h : Interno d l) : Menores d (alturas a l).tail := by
  cases l with
  | nil => simp [alturas,Menores]
  | cons z l =>
    obtain ⟨m,s⟩ := z
    have low (v) (hv : v ∈ alturas a l) : v < d := by
      have le := Limite.altura a (d:=d-1) (l:=l)
        (fun t ht => Nat.le_sub_one_of_lt (h t ht)) _ hv
      have pos : 0<d := by
        cases l with
        | nil => contradiction
        | cons => exact Nat.zero_lt_of_lt (h _ List.mem_cons_self)
      omega
    rw [alturas]
    split
    · exact low
    generalize alturas a l = v at low ⊢
    cases v with
    | nil => simp [Menores,subirDato]
    | cons => exact (List.forall_mem_cons.mp low).2

end Particion592.Interaccion.Arboles
#print axioms Particion592.Interaccion.Arboles.separar
