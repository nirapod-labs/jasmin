- New options `-clear-regs` and `-clear-regs-fence`. Every export function
  ends, after stack zeroization and right before its return, with code that
  sets the caller-saved registers that hold no result to zero and the flags
  to fixed values. `-clear-regs-fence` adds a speculation barrier, `LFENCE`
  on x86-64 and `DSB SY; ISB` on ARMv8-A. On x86-64, the pass clears
  general-purpose registers and `XMM0`-`XMM15`, with `vpxor` on the whole
  `YMM` register, which needs AVX2. Under the Windows calling convention, it
  keeps the callee-saved `RDI`, `RSI` and `XMM6`-`XMM15`. It also clears the
  MMX registers that the code of the export, or of a function it calls, may
  write, for instance with `#spill_to_mmx`, then runs `EMMS`, since the
  System V ABI requires x87 mode at the return of a function. An export that
  writes no MMX register gets neither. On ARMv8-A, it clears `X0`-`X17` with
  `MOV xN, #0`, and the SIMD&FP registers `V0`-`V7` and `V16`-`V31` with
  `MOVI vN.2D, #0`, on all 128 bits. `V8`-`V15` are callee-saved and restored
  in full. The pass is proved correct, and the lemma
  `it_compile_prog_to_asm_ideal_regsP` states that at the return of the
  compiled assembly export, cleared registers, MMX registers included, are
  zero and flags have their fixed values. ARM Cortex-M and RISC-V reject both
  options.
