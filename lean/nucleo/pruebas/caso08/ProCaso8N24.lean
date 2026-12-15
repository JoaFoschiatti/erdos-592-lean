import LocCaso8
import CargarProdK
open Particion592.Nucleo
namespace Particion592.Nucleo.Caso8
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

noncomputable def pg24extra : Nat := tomaNumero% "datos/P8-24.extra"
noncomputable def pg24M : Mundo := presenta baseL 24 pg24extra

private noncomputable def pg24G : Grupo := tomaGrupo% "datos/P8-24.serie"
private theorem pg24Gf0 : pg24G.t.bien pg24M.n pg24M.w := by decide +kernel
private theorem pg24Gf1 : buscar pg24M pg24G.b pg24G.mascara pg24G.t.a pg24G.d.a pg24G.a := by decide +kernel
private theorem pg24Gf2 : buscar pg24M pg24G.b pg24G.mascara pg24G.t.b pg24G.d.b pg24G.l := by decide +kernel
private theorem pg24Gf3 : buscar pg24M pg24G.b pg24G.mascara pg24G.t.c pg24G.d.c pg24G.c := by decide +kernel
private theorem pg24Gf4 : enlaza pg24M pg24G.t pg24G.d 1 pg24G.u := by decide +kernel
private theorem pg24Gf5 : enlaza pg24M pg24G.t pg24G.d 2 pg24G.v := by decide +kernel
private theorem pg24Gf6 : enlaza pg24M pg24G.t pg24G.d 3 pg24G.w := by decide +kernel
private theorem reglaspg24G : Reglas pg24M pg24G :=
  ⟨pg24Gf0,pg24Gf1,pg24Gf2,pg24Gf3,pg24Gf4,pg24Gf5,pg24Gf6⟩

private noncomputable def pg24F : Placa := tomaPlaca% "datos/P8-24.placa"
private theorem pg24Ff0 : pg24F.normal := by decide +kernel
private theorem pg24Ff1 : sinLetras pg24F.n pg24F.nodos := by decide +kernel
private theorem pg24Ff2 : pg24F.giros := by decide +kernel
private theorem pg24Ff3 : seguidas pg24F.m pg24F.nodos pg24F.cola pg24F.reforzar := by decide +kernel
private theorem pg24Ff4 : presenteEn pg24F.n pg24F.nodos pg24F.pago pg24F.acierto := by decide +kernel
private theorem pg24Ff5 : presenteEn pg24F.n pg24F.nodos pg24F.falta pg24F.fallo := by decide +kernel
private theorem pg24Ff6 : buscar pg24M pg24G.b pg24G.mascara pg24F.idiomas pg24F.destinos pg24F.busqueda := by decide +kernel
private theorem pg24Ff7 : saltos pg24M pg24F.n pg24F.nodos pg24F.falta pg24F.idiomas pg24F.destinos := by decide +kernel
private theorem pg24Ff8 : bordes pg24M.n pg24F.n pg24G.t pg24F.nodos pg24F.pago pg24F.cola := by decide +kernel
private theorem pg24Ff9 : pg24F.publica := by decide +kernel
private theorem listapg24F : Lista pg24M pg24G pg24F :=
  ⟨pg24Ff0,pg24Ff1,pg24Ff2,pg24Ff3,pg24Ff4,pg24Ff5,pg24Ff6,pg24Ff7,pg24Ff8,pg24Ff9⟩

private noncomputable def pg24T : TablaProducto := tomaProducto% "datos/P8-24.prod"
private theorem pg24Tf0 : pg24M.w=28 := by decide +kernel
private theorem pg24Tf1 : acaba pg24M.n pg24T.t := by decide +kernel
private theorem pg24Tf2 : registro pg24M.m pg24T.inicio.cant pg24T.t pg24T.inicio.datos := by decide +kernel
private theorem pg24Tf3 : indica pg24M.m pg24T.lista pg24T.inicio.control := by decide +kernel
private theorem pg24Tf4 : carga pg24M.m pg24T.lista pg24T.t pg24T.v pg24T.completar := by decide +kernel
private theorem pg24Tf5 : buscar pg24M pg24T.b pg24T.mascara pg24T.t.a pg24T.d.x pg24T.da := by decide +kernel
private theorem pg24Tf6 : buscar pg24M pg24T.b pg24T.mascara pg24T.t.b pg24T.d.y pg24T.db := by decide +kernel
private theorem pg24Tf7 : enLetra pg24M pg24T.t pg24T.d 1 pg24T.uno := by decide +kernel
private theorem pg24Tf8 : enLetra pg24M pg24T.t pg24T.d 2 pg24T.dos := by decide +kernel
private theorem pg24Tf9 : enLetra pg24M pg24T.t pg24T.d 3 pg24T.tres := by decide +kernel
private theorem pg24Tf10 : porTres pg24M pg24T.t pg24T.v pg24T.d pg24T.separador := by decide +kernel
private theorem prodpg24T : Probada pg24M pg24T :=
  ⟨pg24Tf0,pg24Tf1,pg24Tf2,pg24Tf3,pg24Tf4,pg24Tf5,pg24Tf6,pg24Tf7,pg24Tf8,pg24Tf9,pg24Tf10⟩

private noncomputable def pg24Y0 : Coleccion Testigo := tomaTestigos% "datos/P8-24-0.ped"
private theorem okpg24Y0 : pg24Y0.todas
    (Testigo.ver columnas pg24F.carta pg24T.inicio sinGiros) := by decide +kernel

private noncomputable def pg24Y1 : Coleccion Testigo := tomaTestigos% "datos/P8-24-1.ped"
private theorem okpg24Y1 : pg24Y1.todas
    (Testigo.ver columnas pg24F.carta pg24T.inicio sinGiros) := by decide +kernel

private noncomputable def pg24Y2 : Coleccion Testigo := tomaTestigos% "datos/P8-24-2.ped"
private theorem okpg24Y2 : pg24Y2.todas
    (Testigo.ver columnas pg24F.carta pg24T.inicio sinGiros) := by decide +kernel

private noncomputable def pg24Y3 : Coleccion Testigo := tomaTestigos% "datos/P8-24-3.ped"
private theorem okpg24Y3 : pg24Y3.todas
    (Testigo.ver columnas pg24F.carta pg24T.inicio sinGiros) := by decide +kernel

private noncomputable def pg24Y4 : Coleccion Testigo := tomaTestigos% "datos/P8-24-4.ped"
private theorem okpg24Y4 : pg24Y4.todas
    (Testigo.ver columnas pg24F.carta pg24T.inicio sinGiros) := by decide +kernel

noncomputable def pg24Banco : Banco := (Coleccion.rama (Coleccion.rama (bancoP pg24Y0) (bancoP pg24Y1)) (Coleccion.rama (bancoP pg24Y2) (Coleccion.rama (bancoP pg24Y3) (bancoP pg24Y4))))

theorem pg24Verificado {A : Mundo} (z : Muerto A) (h : Coinciden pg24M A 24) :
    Acredita (Excepcion A columnas) pg24Banco := by
  have a := listapg24F.menu reglaspg24G (M:=A) h
  have u := prodpg24T.correcta (M:=A) h z
  exact (acreditar (acreditar (aceptaP z a u (no_gira _) okpg24Y0) (aceptaP z a u (no_gira _) okpg24Y1)) (acreditar (aceptaP z a u (no_gira _) okpg24Y2) (acreditar (aceptaP z a u (no_gira _) okpg24Y3) (aceptaP z a u (no_gira _) okpg24Y4))))

#print axioms pg24Verificado

end Particion592.Nucleo.Caso8
