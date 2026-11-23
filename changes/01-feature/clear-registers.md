- New options `-clear-regs` and `-clear-regs-fence`. Every export function
  ends, after stack zeroization and right before its return, with code that
  sets the caller-saved registers that hold no result to zero and the flags
  to fixed values. `-clear-regs-fence` adds a speculation barrier, `LFENCE`
  on x86-64 and `DSB SY; ISB` on ARMv8-A. On x86-64, the pass clears
  general-purpose registers and `XMM0`-`XMM15`, with `vpxor` on the whole
  `YMM` register, which needs AVX2. Under the Windows calling convention, it
  keeps the callee-saved `RDI`, `RSI` and `XMM6`-`XMM15`. On ARMv8-A, it
  clears `X0`-`X17`. The pass is proved correct, and a lemma states that
  cleared registers are zero at the return of the compiled export. ARM
  Cortex-M and RISC-V reject both options.
