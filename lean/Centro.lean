import Tinta
import Componer

/-!
# Una señal de encuentro en una sucesión de bloques

Antes y después del bloque elegido se admiten todas las señales de las
bandas prescritas. La definición admite reagrupar bloques consecutivos.
-/
noncomputable section
open Set Filter
namespace Particion592.Interaccion.Espina
open Proceso

variable {M N : Type} {S T U : Banda} {u : M → ℕ} {x y r : Lista}
    {a b : ℕ} {v : M} {s t : List M} {p : List (List M)} {P : Adorno M}

@[simp] theorem peso_append (u : M → ℕ) (s t : List M) :
    peso_lista u (s++t) = peso_lista u s + peso_lista u t := by simp [peso_lista]

@[simp] theorem peso_cons (u : M → ℕ) (m : M) (s : List M) :
    peso_lista u (m::s) = u m + peso_lista u s := by simp [peso_lista]

theorem Tono.dividir (g : Tono S (a+b) x) :
    ∃ l t, Tono S a l ∧ Tono S b t ∧ x=l++t := by
  obtain ⟨e,h⟩ := g
  refine ⟨x.take a,x.drop a,⟨by simp [e],fun _ m => h _ (List.mem_of_mem_take m)⟩,
    ⟨by simp [e],fun _ m => h _ (List.mem_of_mem_drop m)⟩,(List.take_append_drop _ _).symm⟩

theorem Tono.subir (g : Tono S a x) (e : S⊆T) : Tono T a x :=
  ⟨g.1,fun _ m => e (g.2 _ m)⟩

theorem Tono.pegar (g : Tono S a x) (e : Tono S b y) : Tono S (a+b) (x++y) :=
  ⟨by simp [g.1,e.1],fun _ m => (List.mem_append.mp m).elim (g.2 _) (e.2 _)⟩

def Centro (u : M → ℕ) (S : Banda) (P : Adorno M) (T : Banda) : Adorno (List M) :=
  fun z l => ∃ s m t x r y, z=s++m::t ∧ l=x++r++y ∧ Tono S (peso_lista u s) x ∧
    P m r ∧ Tono T (peso_lista u t) y

theorem interior (e : Centro u S P T s x) : s≠[] := by
  obtain ⟨s,m,t,_,_,_,rfl,_⟩ := e
  simp

theorem unico (e : P v x) : Centro u S P T [v] x :=
  ⟨[],v,[],[],x,[],rfl,(List.append_nil _).symm,⟨rfl,by simp⟩,e,⟨rfl,by simp⟩⟩

def Acotado (v : M → ℕ) (P : Adorno M) (U : Banda) :=
  ∀ m l, P m l → Tono U (v m) l

theorem Acotado.pocos (g : Acotado u P U) (f : U.Finite) : Pocos P := by
  intro m
  let _ := finite_coe_iff.mpr f
  let _ := pocos_tonos (S:=U) (u m)
  let i := fun v : {l // P m l} => (⟨v.val,g _ _ v.property⟩ : {l // Tono U (u m) l})
  exact Finite.of_injective i (fun _ _ e => Subtype.ext (congrArg (fun t => t.val) e))

def marco (S U T : Banda) := S ∪ U ∪ T

theorem finito_marco (a : S.Finite) (b : U.Finite) (c : T.Finite) :
    (marco S U T).Finite := (a.union b).union c

theorem Acotado.centro (g : Acotado u P U) (S T : Banda) :
    Acotado (peso_lista u) (Centro u S P T) (marco S U T) := by
  rintro _ _ ⟨s,m,t,x,r,y,rfl,rfl,a,b,c⟩
  rw [peso_append,peso_cons,← Nat.add_assoc]
  exact ((a.subir (fun _ e => Or.inl (Or.inl e))).pegar
      ((g _ _ b).subir (fun _ e => Or.inl (Or.inr e)))).pegar (c.subir subset_union_right)

theorem en_algun_bloque (h : p.flatten = s++v::t) :
    ∃ a b l r, p=a++(l++v::r)::b ∧ s=a.flatten++l ∧ t=r++b.flatten := by
  induction p generalizing s with
  | nil => simp at h
  | cons x p ih =>
    rw [List.flatten_cons] at h
    rcases List.append_eq_append_iff.mp h with ⟨w,rfl,e⟩|⟨w,rfl,e⟩
    · obtain ⟨a,b,l,r,rfl,h,u⟩ := ih e
      exact ⟨x::a,b,l,r,rfl,by simp [h],u⟩
    cases w with
    | nil =>
      simp only [List.append_nil,List.nil_append] at e ⊢
      obtain ⟨a,b,l,r,rfl,h,u⟩ := ih (s:=[]) e.symm
      exact ⟨s::a,b,l,r,rfl,by rw [List.flatten_cons,List.append_assoc,← h,List.append_nil],u⟩
    | cons k w =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj e
      exact ⟨[],p,s,w,rfl,rfl,rfl⟩

abbrev Sitio := Fin 3

def esquema (u : M → ℕ) (S : Banda) (P : Adorno M) (T : Banda) : Sitio → Adorno (List M) :=
  fun i => if i=0 then tono S (peso_lista u)
    else if i=1 then Centro u S P T else tono T (peso_lista u)

def centradas : Set (List Sitio) :=
  {w | ∃ a b, w=List.replicate a 0 ++ 1::List.replicate b 2}

theorem decora_plana {D : Sitio → Adorno (List M)} (i : Sitio)
    (a : D i=tono S (peso_lista u)) (e : Tono S (peso_lista u p.flatten) x) :
    decora D (List.replicate p.length i) p x := by
  induction p generalizing x with
  | nil =>
    have z : x=[] := List.length_eq_zero_iff.mp e.1
    exact ⟨rfl,z⟩
  | cons t p ih =>
    rw [List.flatten_cons,peso_append] at e
    obtain ⟨v,w,h,k,rfl⟩ := e.dividir
    rw [List.length_cons,List.replicate_succ]
    exact ⟨v,by rw [a];exact h,w,ih k,rfl⟩

theorem aplanar (h : Centro u S P T p.flatten x) :
    lenguaje (esquema u S P T) centradas p x := by
  obtain ⟨s,m,t,w,g,z,b,rfl,h,d,k⟩ := h
  obtain ⟨l,r,a,c,rfl,rfl,rfl⟩ := en_algun_bloque b
  rw [peso_append] at h k
  obtain ⟨u1,u2,h1,h2,rfl⟩ := h.dividir
  obtain ⟨v1,v2,k1,k2,rfl⟩ := k.dividir
  let D := esquema u S P T
  have l1 := decora_plana (D:=D) 0 rfl h1
  have r1 := decora_plana (D:=D) 2 rfl k2
  have q : Centro u S P T (a++m::c) (u2++g++v1) := ⟨a,m,c,u2,g,v1,rfl,rfl,h2,d,k1⟩
  refine ⟨_,⟨l.length,r.length,rfl⟩,?_⟩
  have f : decora D (1::List.replicate r.length 2) ((a++m::c)::r) ((u2++g++v1)++v2) :=
    ⟨_,q,_,r1,rfl⟩
  simpa only [List.append_assoc] using Arboles.decora_unir l1 f

end Particion592.Interaccion.Espina
#print axioms Particion592.Interaccion.Espina.aplanar
