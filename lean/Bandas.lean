import Direcciones

/-!
# Construcción de las etiquetas a partir de árboles ordenados

El único dato relativo al orden entre vistas es qué series privadas
y dobles aparecen y en qué orden. La cantidad de hojas de cada vista
queda libre. En cada capa se conserva únicamente la unión de los caminos
a las hojas de las dos vistas.
-/
noncomputable section
namespace Particion592.Etiquetas
variable {L n : ℕ} {d : Duenos}

private theorem minimo {M : Type} (f : M → Fin n) (g : M → ℕ)
    (h : ∀ i, ∃ a, f a=i) (i : Fin n) :
    ∃ m, (∃ a, f a=i ∧ g a=m) ∧ ∀ b, f b=i → m≤g b := by
  classical
  obtain ⟨a,ha⟩ := h i
  have t : ∃ m, ∃ b, f b=i ∧ g b=m := ⟨g a,a,ha,rfl⟩
  exact ⟨Nat.find t,Nat.find_spec t,fun b hb => Nat.find_min' t ⟨b,hb,rfl⟩⟩

private theorem envolver {M : Type} (f : M → Fin n) (et : M → Fin L)
    (lleno : ∀ i, ∃ a, f a=i)
    (ord : ∀ i j, f i < f j → ultimo d (et i).val ≤ 2*(et j).val) :
    ∃ p : Fin n → Banda, (∀ i, (p i).der < 2*L) ∧
      (∀ i j, i<j → (p i).der ≤ (p j).izq) ∧
      ∀ a, (p (f a)).incluye d (et a).val := by
  have asc (i) : 2*(et i).val ≤ ultimo d (et i).val := Nat.le_add_right _ _
  have ac (i) : ultimo d (et i).val < 2*L := by
    have := (et i).isLt
    unfold ultimo
    split <;> omega
  choose a ha la using minimo f (fun m => 2*(et m).val) lleno
  choose b hb lb using minimo f (fun m => 2*L-ultimo d (et m).val) lleno
  have l (m) : a (f m) ≤ 2*(et m).val := la _ m rfl
  have r (m) : ultimo d (et m).val ≤ 2*L-b (f m) := by
    have := lb _ m rfl
    have := ac m
    omega
  have ale (i) : a i ≤ 2*L-b i := by
    obtain ⟨m,rfl⟩ := lleno i
    exact (l _).trans ((asc _).trans (r _))
  refine ⟨fun i => ⟨a i,2*L-b i,ale i⟩,?_,?_,fun m => ⟨l m,r m⟩⟩
  · intro i
    obtain ⟨m,_,h⟩ := hb i
    change 2*L-b i < 2*L
    have u := ac m
    omega
  intro i j l
  obtain ⟨x,hx,bx⟩ := hb i
  obtain ⟨y,hy,ay⟩ := ha j
  have u := ord x y (by rwa [hx,hy])
  change 2*L-b i ≤ a j
  omega

structure Arbol (L : ℕ) (d : Duenos) where
  cantidad : Piso → ℕ
  n : Bool → ℕ
  simbolo : (b : Bool) → Fin (n b) → Fin L
  nodo : (b : Bool) → Fin (n b) → (k : Piso) → Fin (cantidad k)
  ve_marca : ∀ b i, ve d (simbolo b i).val b
  misma : ∀ b i j, i≤j → ∀ k, nodo b i k ≤ nodo b j k
  distinta : ∀ b c i j, simbolo b i < simbolo c j → ∀ k, nodo b i k ≤ nodo c j k
  ancestro : ∀ b c i j k l, k≤l → nodo b i l=nodo c j l → nodo b i k=nodo c j k
  hoja : ∀ b i j, nodo b i 2=nodo b j 2 → i=j
  doble : ∀ b c i j, b≠c → (nodo b i 2=nodo c j 2 ↔ simbolo b i=simbolo c j)
  unica : ∀ b i j, simbolo b i=simbolo b j → d (simbolo b i).val=none → i=j
  lleno : ∀ k t, ∃ b i, nodo b i k=t

namespace Arbol
variable (r : Arbol L d)

private theorem orden (b c : Bool) (i : Fin (r.n b)) (j : Fin (r.n c)) (k : Piso)
    (l : r.nodo b i k < r.nodo c j k) :
    ultimo d (r.simbolo b i).val ≤ 2*(r.simbolo c j).val := by
  rcases lt_trichotomy (r.simbolo b i) (r.simbolo c j) with t|t|t
  · have q : (r.simbolo b i).val < (r.simbolo c j).val := t
    unfold ultimo
    split <;> omega
  · have h : d (r.simbolo b i).val ≠ none := by
      intro p
      by_cases bc : b=c
      · subst c
        obtain rfl := r.unica b i j t p
        exact lt_irrefl _ l
      have u := (r.doble b c i j bc).mpr t
      exact l.ne (r.ancestro b c i j k 2 (by change k.val ≤ 2;omega) u)
    simp [ultimo,t,show d (r.simbolo c j).val ≠ none by rwa [← t]]
  exact (l.not_ge (r.distinta c b j i t k)).elim

abbrev Ind := (b : Bool) × Fin (r.n b)

theorem existe :
    ∃ u : Testigo L d, u.n=r.n ∧
      (∀ b, ∀ i : Fin (r.n b), ∃ j : Fin (u.n b), j.val=i.val ∧
        u.simbolo b j = r.simbolo b i ∧ ∀ k, (u.nodo b j k).val = (r.nodo b i k).val) ∧
      (∀ k, (u.capa k).n=r.cantidad k) := by
  have datos (k : Piso) :
      ∃ p : Fin (r.cantidad k) → Banda, (∀ i, (p i).der < 2*L) ∧
        (∀ i j, i<j → (p i).der ≤ (p j).izq) ∧
        ∀ b i, (p (r.nodo b i k)).incluye d (r.simbolo b i).val := by
    let f := fun x : r.Ind => r.nodo x.1 x.2 k
    let e := fun x : r.Ind => r.simbolo x.1 x.2
    have lleno (t) : ∃ x, f x=t := by
      obtain ⟨b,i,u⟩ := r.lleno k t
      exact ⟨⟨b,i⟩,u⟩
    obtain ⟨p,h,u,l⟩ := envolver f e lleno (d:=d) (fun _ _ => r.orden _ _ _ _ k)
    exact ⟨p,h,u,fun b i => l ⟨b,i⟩⟩
  choose p lim orden marca using datos
  let u : Testigo L d := {
    capa := fun k => ⟨r.cantidad k,p k,lim k,orden k⟩
    n := r.n
    simbolo := r.simbolo
    nodo := r.nodo
    ve_marca := r.ve_marca
    intervalo := fun b i k => marca k b i
    misma := r.misma
    distinta := r.distinta
    ancestro := r.ancestro
    hoja := r.hoja
    doble := r.doble }
  exact ⟨u,rfl,fun _ i => ⟨i,rfl,rfl,fun _ => rfl⟩,fun _ => rfl⟩

end Arbol
end Particion592.Etiquetas
#print axioms Particion592.Etiquetas.Arbol.existe
