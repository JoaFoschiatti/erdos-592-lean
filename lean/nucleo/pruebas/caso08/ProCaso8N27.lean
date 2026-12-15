import LocCaso8
import CargarProdK
open Particion592.Nucleo
namespace Particion592.Nucleo.Caso8
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

noncomputable def pg27extra : Nat := tomaNumero% "datos/P8-27.extra"
noncomputable def pg27M : Mundo := presenta baseL 27 pg27extra

private noncomputable def pg27G : Grupo := tomaGrupo% "datos/P8-27.serie"
private theorem pg27Gf0 : pg27G.t.bien pg27M.n pg27M.w := by decide +kernel
private theorem pg27Gf1 : buscar pg27M pg27G.b pg27G.mascara pg27G.t.a pg27G.d.a pg27G.a := by decide +kernel
private theorem pg27Gf2 : buscar pg27M pg27G.b pg27G.mascara pg27G.t.b pg27G.d.b pg27G.l := by decide +kernel
private theorem pg27Gf3 : buscar pg27M pg27G.b pg27G.mascara pg27G.t.c pg27G.d.c pg27G.c := by decide +kernel
private theorem pg27Gf4 : enlaza pg27M pg27G.t pg27G.d 1 pg27G.u := by decide +kernel
private theorem pg27Gf5 : enlaza pg27M pg27G.t pg27G.d 2 pg27G.v := by decide +kernel
private theorem pg27Gf6 : enlaza pg27M pg27G.t pg27G.d 3 pg27G.w := by decide +kernel
private theorem reglaspg27G : Reglas pg27M pg27G :=
  ⟨pg27Gf0,pg27Gf1,pg27Gf2,pg27Gf3,pg27Gf4,pg27Gf5,pg27Gf6⟩

private noncomputable def pg27F : Placa := tomaPlaca% "datos/P8-27.placa"
private theorem pg27Ff0 : pg27F.normal := by decide +kernel
private theorem pg27Ff1 : sinLetras pg27F.n pg27F.nodos := by decide +kernel
private theorem pg27Ff2 : pg27F.giros := by decide +kernel
private theorem pg27Ff3 : seguidas pg27F.m pg27F.nodos pg27F.cola pg27F.reforzar := by decide +kernel
private theorem pg27Ff4 : presenteEn pg27F.n pg27F.nodos pg27F.pago pg27F.acierto := by decide +kernel
private theorem pg27Ff5 : presenteEn pg27F.n pg27F.nodos pg27F.falta pg27F.fallo := by decide +kernel
private theorem pg27Ff6 : buscar pg27M pg27G.b pg27G.mascara pg27F.idiomas pg27F.destinos pg27F.busqueda := by decide +kernel
private theorem pg27Ff7 : saltos pg27M pg27F.n pg27F.nodos pg27F.falta pg27F.idiomas pg27F.destinos := by decide +kernel
private theorem pg27Ff8 : bordes pg27M.n pg27F.n pg27G.t pg27F.nodos pg27F.pago pg27F.cola := by decide +kernel
private theorem pg27Ff9 : pg27F.publica := by decide +kernel
private theorem listapg27F : Lista pg27M pg27G pg27F :=
  ⟨pg27Ff0,pg27Ff1,pg27Ff2,pg27Ff3,pg27Ff4,pg27Ff5,pg27Ff6,pg27Ff7,pg27Ff8,pg27Ff9⟩

private noncomputable def pg27T : TablaProducto := tomaProducto% "datos/P8-27.prod"
private theorem pg27Tf0 : pg27M.w=28 := by decide +kernel
private theorem pg27Tf1 : acaba pg27M.n pg27T.t := by decide +kernel
private theorem pg27Tf2 : registro pg27M.m pg27T.inicio.cant pg27T.t pg27T.inicio.datos := by decide +kernel
private theorem pg27Tf3 : indica pg27M.m pg27T.lista pg27T.inicio.control := by decide +kernel
private theorem pg27Tf4 : carga pg27M.m pg27T.lista pg27T.t pg27T.v pg27T.completar := by decide +kernel
private theorem pg27Tf5 : buscar pg27M pg27T.b pg27T.mascara pg27T.t.a pg27T.d.x pg27T.da := by decide +kernel
private theorem pg27Tf6 : buscar pg27M pg27T.b pg27T.mascara pg27T.t.b pg27T.d.y pg27T.db := by decide +kernel
private theorem pg27Tf7 : enLetra pg27M pg27T.t pg27T.d 1 pg27T.uno := by decide +kernel
private theorem pg27Tf8 : enLetra pg27M pg27T.t pg27T.d 2 pg27T.dos := by decide +kernel
private theorem pg27Tf9 : enLetra pg27M pg27T.t pg27T.d 3 pg27T.tres := by decide +kernel
private theorem pg27Tf10 : porTres pg27M pg27T.t pg27T.v pg27T.d pg27T.separador := by decide +kernel
private theorem prodpg27T : Probada pg27M pg27T :=
  ⟨pg27Tf0,pg27Tf1,pg27Tf2,pg27Tf3,pg27Tf4,pg27Tf5,pg27Tf6,pg27Tf7,pg27Tf8,pg27Tf9,pg27Tf10⟩

private noncomputable def pg27Y0 : Coleccion Testigo := tomaTestigos% "datos/P8-27-0.ped"
private theorem okpg27Y0 : pg27Y0.todas
    (Testigo.ver columnas pg27F.carta pg27T.inicio sinGiros) := by decide +kernel

private noncomputable def pg27Y1 : Coleccion Testigo := tomaTestigos% "datos/P8-27-1.ped"
private theorem okpg27Y1 : pg27Y1.todas
    (Testigo.ver columnas pg27F.carta pg27T.inicio sinGiros) := by decide +kernel

private noncomputable def pg27Y2 : Coleccion Testigo := tomaTestigos% "datos/P8-27-2.ped"
private theorem okpg27Y2 : pg27Y2.todas
    (Testigo.ver columnas pg27F.carta pg27T.inicio sinGiros) := by decide +kernel

private noncomputable def pg27Y3 : Coleccion Testigo := tomaTestigos% "datos/P8-27-3.ped"
private theorem okpg27Y3 : pg27Y3.todas
    (Testigo.ver columnas pg27F.carta pg27T.inicio sinGiros) := by decide +kernel

private noncomputable def pg27Y4 : Coleccion Testigo := tomaTestigos% "datos/P8-27-4.ped"
private theorem okpg27Y4 : pg27Y4.todas
    (Testigo.ver columnas pg27F.carta pg27T.inicio sinGiros) := by decide +kernel

noncomputable def pg27Banco : Banco := (Coleccion.rama (Coleccion.rama (bancoP pg27Y0) (bancoP pg27Y1)) (Coleccion.rama (bancoP pg27Y2) (Coleccion.rama (bancoP pg27Y3) (bancoP pg27Y4))))

theorem pg27Verificado {A : Mundo} (z : Muerto A) (h : Coinciden pg27M A 27) :
    Acredita (Excepcion A columnas) pg27Banco := by
  have a := listapg27F.menu reglaspg27G (M:=A) h
  have u := prodpg27T.correcta (M:=A) h z
  exact (acreditar (acreditar (aceptaP z a u (no_gira _) okpg27Y0) (aceptaP z a u (no_gira _) okpg27Y1)) (acreditar (aceptaP z a u (no_gira _) okpg27Y2) (acreditar (aceptaP z a u (no_gira _) okpg27Y3) (aceptaP z a u (no_gira _) okpg27Y4))))

#print axioms pg27Verificado

end Particion592.Nucleo.Caso8
